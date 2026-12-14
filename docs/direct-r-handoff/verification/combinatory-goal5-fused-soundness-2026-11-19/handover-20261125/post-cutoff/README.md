# Verification after the focused evidence cutoff

The [index](focused.json) records 204 further compiler runs in the worker with the revised replay bound and three direct checks against the corrected Dune build. All 207 exited successfully. The worker checked the funded frame, nested endpoint, observer and application in runs 211, 236, 237 and 245. Together their public declarations produced five closed assumption reports.

The first canonical Dune alias run exposed a missing import of `ArithmeticTypingOffsetSetup` in the nested endpoint. Commit `799cc787` supplies the import. The repeated alias returned zero. The index retains the original error, the successful alias output and the preceding two-target build. The [clean-checkout record](focused-portability.json) verifies the earlier focused archive at `958ff2f7`.

Run the following from this directory in a checkout containing the handover history. It checks the compiler receipts, source and output hashes, the four replay roots and all three Dune stage receipts. Identical bytes are read from the earlier archive or a Git object.

```sh
python3 verify.py
```
