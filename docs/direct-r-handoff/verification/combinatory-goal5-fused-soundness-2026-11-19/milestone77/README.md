# Original source endpoints at grade one

The final canonical development run for the original rule pair and the high-grade reduction is run 10. Run 11 verifies the successful rank-two lambda application against its original greedy history, the three-sweep counterexample for unrestricted substitution, the selected-variable alignment and the packed-stream bounds. Run 9 captures the earlier renaming failure. The note’s font-cache retry and text extraction are recorded alongside the proof checks. [Development receipts](incremental.json) · [Source hashes](sources.json) · [PDF receipt](note.json)

For a clean replay use `python3 tools/check-step2-handoff.py --revision HEAD --jobs 4` in a full checkout. The fresh driver generates an assumption audit for the selected public declarations, builds the complete theory and recursively kernel-checks it against pristine upstream. The two grade-at-least-two obligations are still hypotheses of `ArithmeticFusedOuterSourceHigh.derive`.
