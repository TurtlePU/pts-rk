# Independent auxiliary allowance and memory descent

Step 2 remains open. Eight new modules preserve all 2,710 prior proof files.

`NormalizedOperationalRanks` proves operational rank existence, uniqueness,
argument strict decrease, result bounds, and raw-replacement invariance using the
auxiliary normal-type judgments. `NormalizedRedexAllowance` assigns a derivation-
independent natural allowance to the raw subject. Grade support bounds it; zero
allowance implies normality. Its exposed-lambda and contracted-head laws supply
exactly the new head cases of a greedy pass.

`NormalizedAllowanceRenaming` proves exact allowance preservation for every
renamed typing witness. `NormalizedAllowanceSubstitution` isolates variable images
as the only source of new lambda heads and bounds replacement by max(R,q).
`NormalizedGreedyDescent` lowers S d to d and proves normality after d greedy passes.
No original type-rank uniqueness or type stability is used by these proofs.

`NormalizedMemorySafety` retains auxiliary typing and allowance for every active
or discarded field, using normal domains at binders. `NormalizedMemorySubstitution`
proves renaming/lifting-compatible substitution for the full memory invariant.
`NormalizedMemoryDescent` lowers the actual existing memory pass, performs the
zero-allowance administrative cleanup, and proves memory normality after S R passes.
Together with the existing raw non-erasing calculus, this gives the same native
profile tower(S R,2*nodes(t)+2) for every original reduction history.

The profile theorem still uses raw memory confluence and erasure lifting. These
native propositions are not EA derivation data or coded bounds for their own proof
construction. The complete bounded auxiliary construction, path assembly, full grade
comparisons, bounded soundness and literal C^(2S) deductions remain open. Existing
native profiles are preserved; these modules provide independent replacements.

Fresh acceptance covers the 74-source closure, not complete repository CI. The
original source, checkers, strong workers, PTS, A/C/J and research note/PDF are unchanged.
