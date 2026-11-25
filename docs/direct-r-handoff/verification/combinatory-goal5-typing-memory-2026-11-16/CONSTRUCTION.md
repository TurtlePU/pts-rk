# Retained auxiliary typing fields and pruning

**Step 2 remains open.** [Fresh verification](CHECKS.md).

`NormalizedTypingMemory` mutually decorates the actual auxiliary context and
typing trees using the existing external memory constructors. Context
certificates are retained through shifts. Every subject/type, stored normal
domain and recursive typing/context premise contributes to the field maximum;
`fields_retained` bounds it by the decoration nodes. Root erasure remains the
ORIGINAL annotated term, and the selected type payload erases to its type.
`memory_supported` derives original `MemorySafe` at the same grade allowance R.
The memory is normal after R+1 existing passes; every memory descendant has
nodes at most `tower(R+1,2*memory_nodes(input)+2)`.

`TypingMemorySubstitution` uses the preceding actual environment conversion
and original memory-substitution theorem. The raw variant derives safety from
the decorated images' safety; the normal variant needs only their garbage
safety, because normal erasures have no redexes. Both bound ALL descendants of
the substituted decorated input by `H(R,M)=tower(R+1,2*M*M+2)` when each input
memory has at most M nodes. Neither assumes typing or rank safety of the result.

`NormalizedTypingPruning` constructs actual auxiliary judgments with every
weak readback script pruned. The context, subject/type fields, grade support
and complete memory decoration are preserved. From `typing_fields(P)<=M`,
`typ_supported R P` and M>=1, every script in the pruned proof has code size at
most `(8*M*M)^(3^H(R,M))`. The dependent application readback B[U] is covered
using the actual single environment and the fixed-grade substitution profile.
This pruning makes no claim to preserve ORIGINAL strong-check acceptance.

The crucial remaining obligation is output simulation: the fields created by
auxiliary hereditary/raw substitution and normalization must be tracked in
these bounded memory computations, with source initialization bounded in
original binary length. A bound on memory descendants is not that theorem.
The target context must be included as an additional carrier component:
an empty source substitution has no image payloads, yet returned typing data
can contain the target wf proof. Its size is not a premise of the existing
memory-descendant theorem and must be accounted for in output simulation.
No complete auxiliary code/construction bound or EA deduction is added here.
The original source/checker/producer, PTS rules and A/C/J are unchanged.
