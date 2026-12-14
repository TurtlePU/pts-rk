# Focused compiler evidence

The [receipt index](focused-receipts.json) covers 430 compiler receipts from eight focused workspaces through 03:21:54 UTC on 25 November 2026. The compilers returned zero 230 times, returned 1 in 194 attempts and timed out six times. The [archive](focused-evidence.tar.gz) preserves the recorded argument lists, source bytes for all 416 distinct revisions and the available logs. Each JSON receipt reports process start and completion. The wrappers did not record individual session retrieval times.

Run the following in this directory inside the handover checkout. It checks the archived receipt fields and hashes, then verifies the historical source maps against the archived source differences and this checkout.

```sh
python3 verify-focused.py
```

Two logs need qualification. The stdout for `indexed-slots-check/run04` was overwritten. Its log contains the operator's reconstruction. The log for `indexed-formation-check/run29` combines output from two overlapping compilers. The archive preserves the operator's `run29-overlap.txt` and the subsequent independent reruns. The count of 430 refers to distinct recorded receipts.

The archive's `historical/rebuild-inputs.json` identifies each frozen workspace's Dune files, driver and generated audit module. `historical/source-deltas.json` identifies revisions that differ from the handover checkout. Milestones 73 and 74 have separate build and kernel receipts. The milestone 75 snapshot identifies its sources at the cutoff, while acceptance was still running. The handover's fresh verification records the later acceptance separately.
