# Repository review notes

Before reviewing a change in this repository, run the environment snapshot helper and include its output in the review:

```bash
node scripts/env-snapshot.mjs
```

Paste the `env-snapshot:` line from the command output verbatim into the **Verification** section of the review so the run can be tied to the change under review.
