# Producer-query coverage (working design, not a theorem)

The scoped query theorem requires a supplied accepted root trace and a
successful focus path. Close those premises without adding them to A.

1. Prove syntax/certificate focus agreement, including exact binder contexts.
   The prepared CertificateTermFocus prototype compares the executable walks.
2. A scoped zipper lifts each local reduction instruction into an instruction
   on the whole source term. Maintain a whole-source reduct plus a focus,
   rather than restarting transport with the expanded local proof size.
3. Match the actual strong-certificate traversals: NAtomic/ALambda/Product/
   Application descend; NExpand follows its computed literal weak-head step;
   WFunction descends; WBeta visits its annotation and argument. These are
   actual existing checker/worker constructors, not an assumed admission rule.
4. For substitution, distinguish the pre-beta root and its contracted root.
   Substitution into an expansion commutes with its literal step. Entering a
   binder extends the cutoff and the zipper. Queries before substitution may
   live in an earlier source reduct; queries after substitution live in the
   contracted root. Ignored annotations remain available in the earlier root.
   This is the crucial unproved call invariant, not supplied by simple focus.
5. Context declaration classifiers and function/product classifier projections
   also need explicit coverage; main subject paths alone do not include them.
6. If every call has such a bounded source-root witness, use the already
   measured producer call count to compose per-query work. Do not require one
   serialized global trace to cover all independent branches in order.

Native source profiles justify numerical bounds only externally. Independent
bounded coherence must still be internalized before using that reasoning in
EA. The normalized-typing route proves qualitative coherence without original
type stability, but its complete internal field/construction bound remains
open; its current NormalizedNativeProfile comparison uses type_rank_unique.

No infeasibility result or blocker to the consistency goal has been proved.
