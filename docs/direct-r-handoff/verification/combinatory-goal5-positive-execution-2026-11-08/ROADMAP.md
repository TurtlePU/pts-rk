# Reassessed route to internal consistency

The accepted stage-zero safety result remains unchanged. Goal 4 is complete;
goal 5 is open. This reassessment put resource accounting for the actual all-stage
workers before extending the native five-family history graph. Its U4 guard
package remains a viable design, but another conditional safety theorem would
not show that admitted source proofs have sufficiently bounded histories.
The worker-accounting portion of step 1 now passes
[fresh acceptance](acceptance/final.json). The source-producer and native-witness
extensions, domain comparison and internal consistency remain open;
[NEXT](NEXT.md) gives the remaining work after this milestone.

1. Instrument application and the three substitution workers, retaining exact
   success and failure. Measure the main-call tree and every literal field;
   separately charge annotated substitution, lifting and target computation.
   Prove a numerical envelope from the inputs alone. Lexicographic descent in
   stage, phase and original certificate size establishes structural termination,
   not a useful resource bound. Keep main-call/field size, primitive charges,
   native auxiliary-witness size and bit costs distinct.
   Ordinary substitution frames do not materialize the transformed subject;
   its native index and the independent Lift/Subst/checking witnesses require
   additional construction and bounds. A bound for the raw main-call trace
   therefore does not yet bound the complete native history.
2. Test the envelope against an independently specified arithmetic domain and
   resource contract. An all-input bound can be much larger than a bound for
   accepted originally typed inputs; refine it using source typing and formation
   ranks if necessary, reusing the existing `RankCompression` preservation
   theorems rather than repeating label compression. A trace of a separately
   specified numerical majorant may
   define a candidate domain independently of checker acceptance and successful
   worker history, but it does not by itself prove initial-segment closure,
   native representability, or comparison with the intended tower cut. Define
   the actual native domain D, checker-trace interpretation and K(C) before
   proving their soundness.
3. Given that compatibility, construct the common native application/substitution
   interface with the proved resource guards. Internally derive source admission,
   the original context/classifier laws and terminal separation. Compare the
   exact typed-equality predicate and finite-ordinal domain, produce the closed
   J(NAT(C)) inhabitant, and verify its Hilbert/MM0 construction. External standard
   realization and raw-Bottom rejection do not supply those deductions.

Application's expansion spine invokes at most one lower-stage substitution.
Preserve that property in the numerical recurrence rather than repeatedly
iterating a lower-stage bound at every spine node. No tower-height bound follows
merely from the stage recursion. Conversely, a loose raw bound does not establish
that the intended restricted domain is impossible.

The cost gate remains incomplete if its envelope omits represented data or
primitive operations, or if the required domain comparison cannot be proved.
The fixed-program obstruction also requires its normal-output/readout and
simulation hypotheses; it cannot be applied to positive-certificate generation
from its complexity label alone.

Source anchors: the actual workers in
`theories/self_consistency/PositiveNormalizationStratified.v`, the completed
conditional safety proof in `PositiveNormalizationPartialSoundness.v`, the
certificate-only estimate in `PositiveNormalizationSubstitutionBounds.v`,
the source budget in `PositiveNormalizationSourceCoverage.v`, and Route B in
`theories/self_consistency/README.tex`. The last explicitly requires an
independent domain and K(C) before their internal soundness. The final MM0
check is part of goal 5 in the research note's introduction.
