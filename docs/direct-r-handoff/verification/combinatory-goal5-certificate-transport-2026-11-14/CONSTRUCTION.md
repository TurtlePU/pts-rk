# Certificate transport and the remaining stage-2 gap

Stage 2 is **not complete**. This checkpoint constructs original checked
certificate witnesses for its three rank-transport lemmas and bounds the
sequential erasure of parallel conversion diagrams. It does not construct an
EA deduction of bounded soundness or of the exact relativized sentence
`C^(2S)`. The source, its checker predicate A, C and the specified J are unchanged.

## What is now constructed

`CertificateClassifier.reconstruct` is a total structural function. From an
accepted six-rule certificate and explicit context classifier packets it
constructs an accepted classifier certificate. Applications use the existing
product extractor and substitution constructor. These context packets are
already outputs of the original full-source compiler; they are not an added
source rule or an assumption of consistency.

`CertificateTypingViews` packages the existing conversion-spine inversion as
checked certificate packets. It also exposes products at arbitrary classifiers
and sorts. All annotations and literal contexts are retained.

`CertificateParallelErasure.erase` and `erase_trace` are explicit functions
from annotated parallel instructions to the original EqualityCode syntax.
Their outputs pass the original equality checker. Product projection gives
accepted equality witnesses for both components; it does not ask for a normal
form. Existence of joining paths still uses the native constructive counted
parallel confluence proof, not a costed executable joining worker.

`CertificateSubjectReduction.instruction_preserves`, `parallel_preserves`
and `path_preserves` construct existential original certificate witnesses.
Product and lambda cases use actual binder transport; application conversion
uses equal substitution. The beta case projects the function's product
conversion, casts the actual argument to the written annotation and substitutes
its certificate into the body certificate. Classifier reconstruction supplies
the final conversion rule's classifier premise.

`CertificateTypeStability.uniqueness` recurses on the common subject, using
checked sort rigidity and product projection. `stability` transports both
input certificates along their joining paths, then applies this uniqueness
construction. These proofs do not invoke the native typing uniqueness,
subject-reduction, type-correctness or type-stability theorems.

`CertificateRankTransport` supplies the exact certificate counterparts of:

- `selected_classifier_grade`, including the original shrink/squeeze/division
  lookup and an explicit weakening-based `unshrink_packet`;
- `application_classifier_bound`, returning a classifier certificate at a
  grade no larger than the supplied product grade;
- `lambda_inputs_bounded`, returning the annotation, body and converted
  argument certificates and the strict domain-grade bound.

They do not assume successful normalization. The original producer and its
native proofs remain unchanged: these are newly checked counterparts, not an
assertion that the producer now executes a bounded arithmetic proof.

## Short parallel evidence and erasure bounds

A `span k t u` is a common reduct reached from both endpoints in k parallel
rounds. `CertificateParallelSpans` proves padding, symmetry, transitivity,
product projection, congruence and simultaneous substitution. Congruence and
substitution use `max(k,l)` rounds. In particular, substituting an argument
with a k-round span into an arbitrary fixed body still takes k rounds,
independently of the number of copied variable occurrences. This improves the
available joining witness; it does not claim that the original flattened
EqualityCode tree has fewer Reduce leaves.

`CertificateParallelErasureBounds` proves an explicit bound for that actual
erasure. Write

    F(N) = (2^N + 4)^(4*N).

A parallel instruction with source size at most N erases to an original
equality tree of mass at most F(N). For a k-round span from t to u there is an
accepted original equality tree of mass at most

    2 + (k+1)*(F(tower(k,nodes(t)))+1)
      + (k+1)*(F(tower(k,nodes(u)))+1).

`run_envelope` bounds every source and target along the finite instruction
list. These are structural data bounds. They do not include numerical
serialization, search/runtime costs, or a bound for the entire typed-transport
construction.

## Why this does not finish stage 2

The qualitative certificate construction composes. The current quantitative
estimates do not yet compose in the original binary input length.

The exact problematic interface is `project_product`. It obtains a short span
from the *number of Reduce leaves in its raw input equality*. Projection and
erasure produce an accepted raw equality, but its number of leaves can be
much larger than the retained parallel height. `uniqueness` can later project
such a constructed equality again, and `stability` also constructs new typing
certificates along the paths. Bounding those later inputs by their expanded
mass and using that mass as the next tower height loses the supplied-tower
comparison. The new short-span lemmas avoid one copying factor, but the current
whole transport theorem does not carry that bound through all these uses.

This is an open quantitative proof obligation, not a counterexample to the
consistency theorem or a proof that the EA route is impossible. A fresh native
kernel check cannot discharge it, and neither can standard-model truth of the
existing source predicate.

The next mathematical gate is to retain parallel evidence through conversion
spines, product projection, classifier reconstruction and subject reduction,
with an invariant tied to the original source throughout the producer's
execution. Prove that the complete coded witnesses and their construction fit
an explicit height whose supplied-tower comparison is established. Strengthen
or replace the constructions here as needed; do not accumulate a second,
unrelated qualitative normalization argument.

Only after that gate should the independent EA development be expanded:
construct the bounded induction deductions for all source/checker and worker
rules, terminal Bottom separation, and `C^(2S)` with every trace variable
relativized. No such deduction was added in this checkpoint. First-order H
transfer, the specified J term and Hilbert/MM0 export remain later stages.
