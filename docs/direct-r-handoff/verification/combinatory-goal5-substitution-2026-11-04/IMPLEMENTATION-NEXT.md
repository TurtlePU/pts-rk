# Next implementation: a computed occurrence-proof substitution

Update, 5 November: this external worker/root contract and its computed finite
weak-head extension are now implemented and freshly accepted in the four
`ResourceSubstitutionSplice/Transform/ComputedBeta/ComputedHead` modules.
The [current native continuation](../combinatory-goal5-transform-2026-11-05/NEXT-NATIVE-TRANSPORT.md)
supersedes this implementation plan. The original design below is retained as
provenance; it is not a claim that the external implementation remains absent.

Read-only design, 5 November 2026. No implementation or new proof acceptance is
claimed. This refines [NEXT-NATIVE-SUBSTITUTION.md](NEXT-NATIVE-SUBSTITUTION.md)
using the unchanged `ResourceTyping` constructors and the accepted
`ResourceSubstitutionGeneral` and `ResourceSubstitutionHeadReduction` endpoints.

## Concrete total functions

Use a structural worker and a pure stream-closing wrapper. Checker validation
is optional. Proposed names below are new APIs, not existing declarations.

```text
walk : forall n, nat -> Term nat n -> code -> list code -> WalkResult
WalkResult = Done(output : code, used : list(code * code), rest : list code)
           | BadProofShape(path) | UnsupportedProduct(path)
           | BadArgumentList(path) | NeedReplacement(path)
```

The pair in `used` is `(expected resource type, literal replacement proof)`.
Paths identify source-child and argument-list positions; they carry no validity
claim. `walk k M d stream` performs these exact cases:

| Original source / proof | Computation |
| --- | --- |
| `U r` / `rconst` | Keep `rconst`; consume nothing. Selection of the inert sort is checked separately. |
| `var i` / `rvar A`, `fin_number i = k` | Pop `q`, return **that literal q** and record `(A,q)`; never recurse into q. |
| `var i` / `rvar A`, other i | Keep `rvar A`; consume nothing. The target source variable changes through original substitution, not through the proof code. |
| `lam ann body` / `rabs db` | Recurse on body at `S k`, then rebuild `rabs`. Do not consume a proof for the annotation. |
| `app f v` / `rapp df ds` | Transform df first; then transform each entry of the literal `rnil/rcons` list ds against the **same v**, threading the remaining stream left to right. Rebuild `rapp`. |
| `Pi D B` | Report `UnsupportedProduct`; the existing resource checker has no product rule. |
| Any mismatched constructor/list shape | Report the corresponding structural error. |

Termination follows structural recursion on the **original source term**. In
an application, a local structural fold on ds calls the already available
recursive callback for the strict source child v. Arbitrarily many repeated
uses of v are allowed. Lambda annotations are not traversed by this resource
worker. Neither extracted q nor newly constructed output becomes a recursive
input. No fuel or target-acceptance oracle is needed.

Parse a raw stream with a separate total `read_stream : code -> option(list
code)` recognizing exactly `rnil/rcons`; it does not inspect entries. Define
`close_walk k M d stream` to run walk and require an empty remainder. Its only
additional mandatory failure is `UnusedStream(rest)`; a raw-stream entry point
also has `BadStream`. Neither function invokes infer or analyse. Malformed
resource-type labels and rejected replacement proofs need not make this pure
worker fail: its correctness theorem is conditional on accepted source inputs.

For diagnostics only, an optional `validate_rewrite selected M u d result` may
use the unchanged `analyse`/`eval` and `infer` to distinguish
`SourceAnalysisFailure`, `SourceRejected`, `ReplacementRejected(position)` and
`Incompatible(position,A,inferred_type)`. Fix its validation order separately.
These are **optional checker errors**, not worker errors or prerequisites to
accepted-source coverage. No component needs to test target acceptance.
Unconsumed suffix entries are not inspected by the core worker.

The correctness specification quantifies over
`M : Term nat (S (k+n))` and `u : Term nat n`; neither u nor selected is needed
by the pure proof transformer itself.

The target source is literally `@Syntax.subst_at nat k n M u`. At a binder the
recursive specification uses cutoff `S k` and the same **base u**. Its effective
replacement is shifted once more: `lift^(S k) u = shift(lift^k u)`. Thus the
same replacement certificate works by `ResourceAnalysisShift.infer_shift`.
Do not both pre-shift the base u and raise k in this API: that would shift twice.
Original `replace/push` handles all annotation occurrences, including products
inside annotations, even though those consume no resource proofs.

## Induction invariant identifying the computed output

Define `selected_types k G` as the ordered list of labels at entries `(k,A)`.
Define a partial, computational `splice k G Ds`: retain `(i,A)` for i<k;
replace each `(k,A)` by the next supplied context shifted k times; and retain
`(i-1,A)` for i>k. Require exactly one D per selected occurrence. Repeated equal
labels and repeated equal proof codes remain separate entries.

The main worker theorem must quantify over an arbitrary untouched suffix:

```text
infer selected M d = Some(G,A)
Forall2 (fun (expected,q) D => infer selected u q = Some(D,expected))
        (zip (selected_types k G) qs) Ds
length qs = length(selected_types k G)
=> exists output,
   walk k M d (qs ++ suffix)
     = Done(output, zip(selected_types k G,qs), suffix)
 /\ infer selected (subst_at M u) output
     = Some(splice k G Ds, A).
```

Here `splice` is defined only on the certified matching lengths (or its Some
result is exposed explicitly). Prove the statement by the worker's source
induction, with a local `check_args`/proof-list induction. The source infer
equation keeps the actual input proof d in the invariant; induction merely on
an existential resource derivation would lose that computational connection.
The arguments clause preserves the literal expected resource-type list and
processes every repeated use, including the erasing `rnil` case.

Essential helper lemmas, in implementation order:

1. Exact raw list parsing and worker constructor equations; stream-prefix
   accounting, including exact `used` order and untouched suffix.
2. `selected_types`/splice splitting over context append, with the corresponding
   stream split; no sorting, deduplication or exchange rule.
3. Repeated zero-shift of u preserves the **same q**, classifier and shifted
   context, using existing `infer_shift`.
4. Binder equations: selected types at cutoff S k of the body equal those at k
   of its outer context; inserted contexts have no local-zero entry;
   `bound(splice(S k) G Ds)=bound G`; and
   `outer(splice(S k) G Ds)=splice k (outer G) Ds`. Here Ds always contains
   base-u contexts: splice itself performs the k or S k shifts.
5. Original `subst_at` constructor/variable equations, including the annotation
   and body of a lambda. These are original Syntax equations, not resource
   assumptions. Accepted-source scoping is already available from
   `ResourceSubstitutionGeneral.resource_scopes`.
6. At k=0, infer_args decomposition pairs `bound G` with the actual raw stream
   entries and their contexts, and the splice is a permutation of
   `outer G ++ concat Ds`. Reuse the reasoning of `beta_assignments` for this
   **computed** context instead of choosing new existential contexts/proofs.

## Public accepted-root contract

Add `contract_beta {n} (body : Term nat(S n)) (input : code) : RewriteResult`:
recognize the
literal `rapp(rabs db)ds`, parse ds, then call close_walk at zero. This pure
entry point does **not** check source acceptance. Acceptance of
an arbitrary input reconstructs this shape, exactly as in existing
`accepted_beta`. Prove:

```text
infer selected (app(lam ann body)u) input = Some(K,B)
=> exists output H,
   contract_beta body input = Rewritten(output, ...)
 /\ infer selected (subst body u) output = Some(H,B)
 /\ Permutation H K.
```

This is the missing connection to `accepted_beta`: the witness is **the exact
output of the new total computation**, not a fresh code obtained from
`infer_complete`, and it requires no target proof/acceptance premise. Do not
claim equality with the existential witness of the old theorem. After this
result, the existing function-position/finite-path proof can be refined to
thread computed outputs, keeping argument-certificate lists unchanged. That is
later work, not part of this first worker milestone.

## Refutation tests and stopping boundary

- Empty stream with a selected occurrence must fail; a nonempty leftover must
  fail even when its unused proof would be accepted.
- Two equal types with different replacement proofs must preserve both slots
  and their order. Test function-first traversal and repeated argument entries.
- Erasing argument lists consume nothing and require no resource proof of u.
- Under a nested binder, the same proof q checks the shifted u. The existing
  three-occurrence example consumes three proofs while substituting all four
  literal sites, including the annotation.
- Malformed proof lists, rejected source residuals and mismatched replacement
  classifiers have separate optional diagnostic outcomes. Only malformed
  structure, shortage and leftover stream force the pure worker to fail.
- Re-run the rejection-revival and positive-to-structural-failure examples as
  **boundaries**: make no rejection-preservation claim for the unchecked worker.
- The enclosing-binder order example must not yield a claim of unchanged
  literal classifier for arbitrary contextual beta. This worker substitutes
  only base-u replacements lifted past its surrounding local binders; it does
  not silently turn ordered arrow domains into multisets.

The first deliverable is one total external pure worker/wrapper and its computed
accepted-root theorem with these regressions. No native program, complexity
bound, general rejected-candidate preservation, contextual binder preservation,
normalization or internal consistency follows from it.
