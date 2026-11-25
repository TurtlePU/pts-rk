# From external resource substitution to an internal operational invariant

Update, 5 November: external implementation gates 1–2 below are now
freshly accepted, together with a total driver for supplied weak-head schedules.
Native gates 3–4 remain open. See the
[current native continuation](../combinatory-goal5-transform-2026-11-05/NEXT-NATIVE-TRANSPORT.md).
The earlier existence/compatibility results and original plan follow unchanged.

The external function-head parser has [fresh acceptance](acceptance/final.json).
General simultaneous substitution, root-beta preservation, the binder-order
boundary and finite weak-head preservation have separate
[joint fresh acceptance](general-acceptance/final.json). Both audits include
exhaustive public reports, full recursive kernel checking, exact pristine
assumptions and source/Git preservation. None constructs a native substitution
program.

The earlier finite native triple frame now also has recovered full acceptance.
The [combined postcheck](FINAL-CHECK.json) verifies its release, both external
audits, all1779 current proof-source hashes and the current note/PDF. This
evidence does not extend the finite native frame to general substitution.

## What the external theorem supplies

`ResourceSubstitutionGeneral.resource_substitution` uses a separate replacement
derivation for every literal occurrence in the source context. The target
context is their ordered concatenation. Under a binder it constructs the local
variable witnesses and shifts the old replacements; original `Syntax.replace`
also transforms annotations. Erasure and repeated argument premises are cases
of the same mutual induction.

`accepted_beta` starts from an arbitrary accepted raw certificate for an
original root redex. It constructs a target certificate at the same resource
classifier and proves a permutation between the two contexts. It assumes no
target derivation, acceptance, or original-PTS typing. This constructive
existence proof is not yet a total function transforming raw proof streams.

The fixed-head parser is a separate executable result: it retains the expected
classifier and derives compatibility from actual accepted source comparisons.
Under independent compatible child analyses, both checker outcomes agree.
Its stronger reverse direction uses external regularity to reconstruct a
discarded type check; literal residual syntax need not agree.

## Boundaries that the next interface must respect

* Free occurrence order can change during accepted root substitution.
* A false source residual can become structural target failure.
* Naive rewriting can revive rejection at the same context and classifier.
* Under an enclosing binder, occurrence reordering can change the classifier
  itself. For `F = [ground] => ground`, the checked source
  `lambda z. (lambda x. x z) z` has domain `[ground,F]`, while its usual target
  `lambda z. z z` has domain `[F,ground]`. No raw target certificate realizes
  the exact source classifier. Both terms are resource-typable; no original-PTS
  typing of this example or impossibility of consistency is asserted.

Consequently, arbitrary contextual beta preservation at identical ordered
resource types is false for this checker. Weak-head contexts avoid this binder
problem: `ResourceSubstitutionHeadReduction.accepted_steps` transforms the
function premise and retains the same argument-certificate list, feeding each
constructed certificate to the next step. Its empty-context corollary preserves
the context literally. A route using general reduction contexts instead needs an explicitly
proved treatment of resource-type equivalence, including ordered arrow domains.
Neither alternative may silently replace lists by multisets.

## Next implementation gate

The concrete worker API, cutoff convention, exact output invariant and helper
lemmas are specified in [IMPLEMENTATION-NEXT.md](IMPLEMENTATION-NEXT.md).

1. Implement the source-directed proof-stream transformer. At the selected
   variable occurrence consume one replacement proof; under a lambda raise the
   cutoff; at applications process the function and repeated argument premises
   in source occurrence order. Retain exact annotated source substitution and
   report malformed streams, unused entries and incompatible shapes explicitly.
2. Prove its accepted-source coverage against the unchanged checker. The
   general existence theorem supplies the mathematical specification, not the
   executable result or its complexity bound. Preserve separate source/target
   contexts and distinct slots even for equal proof codes.
3. Encode an independent native traversal and construct its output generation,
   scope, analysis graph and forward low-validity map. Actual comparison and
   context-operation witnesses may be inputs; desired output graphs, validity
   or equality may not. Standard realization must apply the actual constructed
   program. Check complete types instead of assuming the finite frame's rank15
   remains sufficient.
4. Compose this operation through represented weak-head steps and finite paths,
   including reentry at newly produced root redexes. This is preservation along
   supplied paths, not termination or a normalization theorem.

Full Analysis regularity is not a prerequisite to forward validity transport
on the compatible fixed-head frame: forward transport discards checks.
Arbitrary accepted-source coverage still needs native compatibility/shape
reconstruction; the external use of `code_eqb_correct` does not provide it.
A stronger reverse interface additionally has to reconstruct discarded checks.
The proposed native regularity route needs comparison-truth transport and
context declaration validity, whose rank-correct constructor closure remains
open. See the [forward-only review](../combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/substitution-review/FORWARD-ONLY-ADDENDUM.md).
A later [state-observer review](../combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/substitution-review/STATE-OBSERVER-ADDENDUM.md)
gives an unformalized constructor plan for a separate right-state observer.
Splitting observers removes one product-rank obstacle, but the pair-versus-atom
rule still lacks the data for the analogous direct left-state fold. This does
not establish comparison-validity transport or a necessity for the first
forward gate.

It is not yet proved that weak-head preservation alone suffices for the intended
consistency proof. Adequacy for all six original PTS rules, dependent conversion,
type-sensitive Bottom separation, uniform internal certificate soundness and
the exact closed inhabitant of `J(NAT(C))` remain distinct obligations. External
normalization or resource acceptance cannot supply those missing internal
derivations.
