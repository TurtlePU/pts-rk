# Next gate: native transport of the computed substitution

The four external modules now compute the proof-stream transformation, close
the root-redex stream, and thread its actual outputs through supplied finite
weak-head schedules. Their accepted-source theorems retain the literal result
classifier and prove a context permutation. The [fresh four-module acceptance](acceptance/final.json) includes complete
recursive kernel checking and exact pristine assumptions; the
[focused wrapper evidence](worker-beta/RESULT.md) retains development feedback. This
document proposes the next native construction; it does not claim that it exists.

## Preserve the computational specification

Use the actual [worker](../../../../theories/self_consistency/ResourceSubstitutionTransform.v),
[root wrapper](../../../../theories/self_consistency/ResourceSubstitutionComputedBeta.v)
and [finite-schedule implementation](../../../../theories/self_consistency/ResourceSubstitutionComputedHead.v).
The native interface must retain encoded cutoff, original annotated source,
resource proof, ordered replacement stream, output proof, used-label/proof log
and untouched suffix. Its source-substitution companion also retains the base
argument, source/target scope and substituted source. Encode selected sort,
resource contexts/classifier and literal residual programs in the analysis
layer, rather than adding them to the pure worker's decisions.

At a selected variable, consume one literal proof and never traverse it.
An application processes its function first, then every argument-proof entry
against the same argument source. Equal labels or equal proofs keep separate
slots. A lambda raises the cutoff while retaining the same base argument;
its effective replacement is shifted once more. Original substitution changes
the annotation too, although the resource worker consumes no proof there.
Erasing argument lists consume nothing. Preserve the explicit malformed,
shortage and leftover outcomes; a successful unchecked computation need not
start from an accepted certificate.

## First implementable native component

Start with the **selected-variable/stream-cons clause**, followed by the empty
and cons argument-list clauses. Define an independent operational driver with
literal constructor indices: at cutoff `k`, `var k / rvar A` and stream
`q :: tail` produce `q`, log `[(A,q)]`, and `tail`. Supply generation of input
data, including `q`, and genuine numeral/stream constructors; derive generation
of the constructed log, remaining stream and output. This first clause does
not require a code-valued destructor for arbitrary C1 inhabitants.

For its analysis consumer, take an independently supplied replacement analysis
of the base argument at the expected label `A`, together with independent
lifting drivers for its effective replacement under `k` binders. Reuse
`ResourceAnalysisLiftEndpoints.endpoint target arguments` to obtain each lifted
analysis and `ResourceAnalysisLiftGeneration.generation arguments output` for
its source generation. Both existing complete consumer types are in `U15`.
The result proof is exactly the supplied `q`; no analysis of the substituted
body is an input. Standard realization must identify this clause with
`walk_variable_selected`, including the literal suffix. Then the list-cons
clause must thread the first result's suffix into the second traversal and
concatenate logs in that order.

This is an initial component, not arbitrary accepted-source coverage. That
coverage must construct the expected-label alignment from actual source
comparisons, or supply an independent compatible input frame and separately
prove its coverage. External `code_eqb_correct` is not a native transport term.

## Complete the one-way native gate

Extend the independent driver through source/proof constructors and a separate
annotated source-substitution traversal. Native constructors must determine
each output index; no constructor may admit a desired output Analysis, Gen4 or
Valid witness. Derive output generation and scope, then construct the target
Analysis/Arguments graph using ordered context splicing. Prove the needed
Bound/Outer/Append equations from operation witnesses, preserving the two
literal contexts rather than assuming an exchange rule or the same context.

Finally construct an original-PTS term
`Valid(input residual) -> Valid(output residual)` for the actual root frame.
The input residual includes the replacement checks: source-body validity alone
cannot justify an arbitrary supplied replacement proof. Keep the existing
rank-1 Valid predicate and literal computed residual programs. Reuse the
finite triple's graph/guard/forward-map pattern and checked standard spine;
do not infer the new complete type rank from its `U15` bound. Check all new
types and exact-rank padding explicitly. Open output algebras where needed;
Gen4 does not authorize an unrestricted C1-to-C1 fold.

The decisive standard theorem must apply these actual native terms to the
exact output of `walk`/`contract_beta`, with exact original annotation and
residual evaluation agreement. Iteration then consumes the constructed output
analysis/generation in a supplied next traversal or weak-head schedule.
Generation alone is not a producer of the next operational driver.

Unrestricted rejected-outcome preservation and literal classifier preservation
under arbitrary enclosing binders are false for this unchanged checker.
Reverse transport and full native regularity are stronger optional gates, not
premises of the first compatible forward map. Original-PTS adequacy, Bottom
separation, uniform internal soundness and the exact consistency sentence
remain distinct obligations.
