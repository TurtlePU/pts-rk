# Next: independent annotated source substitution

The unselected-variable gate supplies a native operation with eight raw indices:
cutoff, source input/output, proof input, stream, proof output, use log and rest.
The genuine `Index.Lift k j i` edge determines both variable indices. Actual
consumers construct generation of all endpoints and fold constructor payloads;
standard realizations identify the original `push`/`subst_at` result and exact
external `walk` result, with original scope proved independently. These facts
supply neither arbitrary-inhabitant inversion nor target Analysis/Valid.
See COMMANDS.md for the actual acceptance status and evidence.

## First implementation obligation

Construct an independent native relation `Subst k v M M'`, where `v` is the
CURRENT already-lifted replacement. Preserve all original annotations.

First compare `InternalReplacement`/`ReplacementRealization`: they already
handle annotated substitution and scope on the OLD U0-fold carrier. Reuse
those equations and scope lemmas where their types apply. The present resource
carrier uses a U1 fold; `ResourceCarrierBridge.down` goes from it to the old
carrier, without an inverse/eta theorem. The old relation alone therefore does
not construct this gate's new-carrier output or generation. Do not duplicate
existing lemmas or silently assume an upward bridge.

- Selected variable: return `v`; use genuine cutoff/numeral and independent
  input generation, without resource Analysis or an occurrence-stream slot.
- Unselected variable: use the existing inverse-position `Index.Lift k j i`.
  Reuse its endpoint generation consumers; do not add an inequality oracle.
- Sort: keep its code unchanged, with genuine numeral data.
- Application: recurse on both children at the same `k,v`.
- Product and lambda: recurse on the annotation at `k,v` and the body at the
  successor cutoff and `v'`; require a genuine `SourceLift.Lift Zero v v'`
  edge. Annotations consume no resource-proof slots, including under erased
  arguments and in products rejected by the resource worker.

Derive output generation by an actual native fold, not a target-generation
field. Check complete ranks explicitly; no cumulativity or target theorem
premises. Start standard coverage at `v = lift_term k u`, and identify the
output with ORIGINAL `subst_at k M u`, including every annotation. Treat
scope as a separate invariant with genuine original scope/index bounds.
The already checked external transformation and original variable equations
are the reference, not a replacement typing judgment or `infer_complete`.

First source reads:

```sh
rg -n 'Definition|Fixpoint|Theorem|Lemma' theories/self_consistency/ResourceSourceLift.v theories/self_consistency/ResourceSourceLiftRealization.v
rg -n 'subst_at|lift_term|push_selected|push_other' theories/self_consistency/ResourceSubstitutionTransform.v theories/Syntax.v
```

Before fixing the general Walk encoding, choose its semantic motive explicitly.
The current selected and unselected clauses use motive U6. A full consumer type
in U13 does not let those families eliminate directly into Analysis fibres in
U12. The existing base-to-target Analysis pattern needs motive U13. Reuse the
index/constructor programs through actual suitable algebras, not a callback
assuming target Analysis or a claimed arbitrary-inhabitant inversion. Check the
complete general method/family ranks, especially if a method stores a U16 chain.

## Subsequent steps towards internal consistency

1. Complete raw annotated substitution above, then add constants/empty lists
   and general native Walk/Arguments. Each exact child suffix becomes the next
   input; applications visit the function first, then each argument-proof slot.
   Use actual ordered-log append. The old Arguments family is selected-only.
2. Construct target Analysis and forward the SAME U1 Valid predicate. Supply
   independent compatible base replacement evidence and actual lift chains;
   derive lifted evidence by current programs. Prove ordered-context splice
   and accepted-source label compatibility from comparison truth, not Can2.
3. Compose finite schedules and reentry, preserving the exact computed proof,
   source, residual and context invariants. External finite weak-head execution
   already exists; it is not yet a native normalization program.
4. Prove adequacy for all six ORIGINAL PTS typing rules, particularly dependent
   application and conversion. Original annotations and rules stay intact.
5. Establish Bottom separation and uniform internal soundness on the precise
   represented domain; construct the stated consistency inhabitant and verify
   its construction in MM0. External bounded instances alone do not give it.

Keep the counterexamples: rejected sources can become accepted; structural
failure differs from false residual; ordered enclosing-binder classifiers need
not survive arbitrary contextual beta literally. Do not claim a native total
producer, arbitrary Church no-junk, full traversal or consistency from these
local constructor/consumer theorems.

## Continuation and checks

Preserve all pre-existing proof bytes and all current source versions accepted
by this gate. Use source-only feedback snapshots with the unchanged pinned
`tools/check-rocq-dev.sh`; the inherited archived Dune-project collision is not
a reason to modify archives or CI. Warm exact source/object pairs are feedback
only. Review the actual closure and full public inventory before fresh checking.
Retain full recursive VM checking, fresh pristine comparison, source hashes,
Dune reachability and Git-preservation gates. No staging/commit/push is implied.
