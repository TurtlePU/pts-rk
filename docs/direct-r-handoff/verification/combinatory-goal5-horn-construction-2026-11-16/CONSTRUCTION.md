# Complete construction of the common auxiliary table

Step 2 remains open. This checkpoint measures the actual finite-table
algorithm and removes the small-input exception for Bottom proof codes.

The thirteen added modules parse the existing normal/atomic/weak scripts,
decode every local Horn rule, enumerate all bounded binary candidates, charge
failed parses and guards, construct substituted premises and shifted lookup,
serialize all ground labels, saturate the finite program, encode its table,
and check one query. The raw size gate precedes instance parsing; successful
re-encoding proves that this has exactly the existing universe as its value.
All bounds retain the existing word-operation cost convention.

`NormalizedTableConstruction.build_value` identifies the measured output with
the original program/table. `NormalizedConstructionBounds.all_work` bounds
construction, emitted code, and one query by

    tower(12 L² + 1323 L + 1421, 2),

where L is the ORIGINAL binary source length, not expanded certificate size.
`NormalizedTranslationTables.records` covers the literal history produced from
`ExplicitTranslationExecution.output` directly. No equality between this
history and the decorated cached translation is assumed.

`BottomSuppliedTower` uses only syntax: a decoded Bottom claim has code size
at least 19, and the exact binary length is `2 length(binary c)=7 size(c)+5`.
Consequently L is at least 64. The cubic height `2048(L+1)^3+8192` is then at
most `p/2`. The actual Bottom case needs no finite small-input allowance and
does not use source typing soundness to establish this comparison.

Remaining: one shared construction with all actual repeated query costs;
original producer-field/history serialization time; the coded context/readback
data used in the internal invariant; and actual `ElementaryArithmetic.derives []`
proofs of bounded soundness and the literal fully relativized C^(2S).
The existing source history resource theorem measures stored data, so it is
not silently promoted to a serialization-time theorem. Native correctness,
bounded witnesses and standard truth are not EA deductions.

[Verification and exact commands](CHECKS.md). No PTS/checker rules, A/C/J,
strong workers, prior proof files, manuscript/PDF, or Git index were changed.
