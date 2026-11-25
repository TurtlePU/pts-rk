# Milestone 75

This milestone verifies the earlier snapshot of the rank-one construction. Its 138 audit roots reported closed assumptions for all 185 named declarations. Dune built 3,125 canonical source files and the generated audit. The recursive kernel checked all 3,126 project objects and 235 external libraries. Its complete assumption footer matched the pristine Ranks footer byte for byte. [Coverage](coverage.json)

The first kernel run reached its 1,200-second limit. A second invocation on the same built objects completed in 1,336.573 seconds with a 3,600-second limit. Both invocations used VM checking. The [attempt records](attempts.json) distinguish the two outputs and their retrievals.

Run `python3 verify-coverage.py` in this directory to check the archived reports, the recursive object list and the full assumption comparison. The source map also matches the frozen map in the [focused handover archive](../handover-20261125/focused-evidence.md). Later changes to the observer, application budget and nested return are covered by the handover checks.
