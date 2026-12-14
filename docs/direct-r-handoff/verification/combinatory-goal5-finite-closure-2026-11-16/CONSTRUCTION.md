# Shared finite auxiliary proof tables

**Step 2 remains open.** Six modules give an explicit finite Horn saturation
algorithm, a checked encoded proof table, all fourteen existing auxiliary
typing/readback rules, coverage of every existing auxiliary derivation, and
finite enumeration of all local instances within a supplied field-code budget.

The actual algorithm retains only one row per derived conclusion. It reaches
the least closure after at most one more pass than the number of input rules.
Its word-operation charge is at most `40*(weight(rules)+1)^4`. Every retained
row is an input rule whose premises occur earlier. The literal encoded table
checker is sound and complete for the generated table. A separate serialization
bound is conditional on the numeric labels' bound; it is not a bit-cost theorem.

Readback is split into local rules. Their guards perform at most one weak-head
step; they do not call full normalization on arbitrary enumerated candidates.
The seven typing rules retain the original auxiliary premises, including the
normal argument typing and all classifiers. Coverage reconstructs the existing
auxiliary judgments and successful readback. This does not alter the original
six-rule checker or sixteen-rule source.

`NormalizedHornUniverse.universe F` enumerates every candidate whose complete
local code has size at most F; it contains at most `2^(6*F+1)` candidates.
Bounded completeness requires a derivation all of whose local fields fit F.
Finite support alone supplies no bound on F in original binary source length.
That bound, full enumeration/validation/label-construction costs, coded
confluence/lifting, actual producer composition and actual EA deductions remain.

`support/generate_codec.py` is the original codec generator. The canonical
universe proof additionally clears an unused acceptance hypothesis before
induction; canonical source snapshots, not regeneration, are authoritative.

The first fresh audit failed because its declaration extractor mistook match
patterns for declarations. The failed attempt is preserved. The extractor was
corrected without changing proof sources; the replacement source-only audit,
recursive VM check and fresh-pristine assumption comparison all passed. One
first-attempt pristine VM tool-session ID was lost at compaction; its on-disk
completion was observed, not presented as a raw tool receipt. Every replacement
acceptance completion was retrieved with an exact receipt.
