# Executable typing skeleton and packet costs

**Step 2 remains open.** Ten new modules and two auxiliary revisions separate
actual transport computation from discarded conversion-equality interiors.

`CertificateTypingSkeleton.strip` preserves every original typing field and
premise and the literal normalization producer output. Conversion equalities
are placeholders; the stripped tree is not asserted to pass the original
checker. Actual equality filling returns exactly the same output/work pair on
an original tree and its stripped counterpart.

Raw substitution, binder conversion and views have exact agreement with the
original operations. `CertificateSkeletonTransport.visit` handles every one
of the five annotated parallel instructions, including dependent beta and its
argument conversion. It uses only retained fields, not old equality interiors.
`CertificateRankedParallel.instruction_cached_exact` attaches its executable
result equation to the same checked witness and existing rank/structure bounds.
The old public view and transport statements remain unchanged short corollaries;
all 14 previous statements were checked byte-for-byte.

`CertificateSkeletonPaths.follow_bounded` composes the actual output of each
visit, even though the intermediate skeleton is not itself checked. Strip
invariance proves that using it gives the same next structure as its original
checked counterpart. The original finite trace and rank allowance are retained.
`BinarySkeletonExecution.binary_execution` fills the resulting skeleton with
actual normal-order equalities. Its accepted original output has the requested
subject/type and complete tree code bounded by tower(8*(L+1)^3+400,2).

`CertificateSkeletonPacketCost` counts actual input/output stripping plus
original substitution/binder workers. These costs are polynomial in input
structure/context/term mass. The binary theorem currently bounds the final
filling work only: endpoint computation, recursive visits and their cumulative
packet costs still need a whole-run bound. Complete producer-query coverage
and actual EA deductions remain open. The producer does not compute transport
itself; these witnesses serve its correctness proof's local grade queries.

Native endpoint profiles still use native rank coherence. This group neither
assumes that coherence as an EA axiom nor provides its independent internal
proof. The exact final obligation is actual `ElementaryArithmetic.derives []`
data for bounded soundness and literal fully relativized C^(2S), not native
standard-model truth or additional witness-existence results.

[Fresh acceptance and all retained feedback](CHECKS.md).
