# Common-stage successful-history design

Read-only mathematical design, not implemented or kernel-checked. It extends
`workers`, `app_with`, `subN_with/subA_with/subW_with`, and the existing
`application_with_safe`/`substitution_with_safe` blueprint. No total native
producer or resource admission is inferred.

## One mutual graph, with stage erased only from safety

Use five mutual families: the existing HN/HA/HM/HW successful substitution
outcomes plus

`AP(f,df,a, u,du,b, dout,e)`.

AP retains literal application input term/certificate codes and both input
answers; its output subject is literally `TApp(f,u)`. Its normal output code
is `dout`, and its answer is `e`. No stage or whole-worker equation is a field.
App lambda refers recursively to HN; the new normal-head atomic substitution
clause refers recursively to AP. Thus these are mutual recursive premises
replaced by motives when folded, not nonrecursive rank-18 history guards.
All existing successful stage-zero clauses are reused unchanged.

Erase the stage of a *successful* execution for safety. Keep stages in the
external exact execution relation: failure depends on the stage (apply_at 0
always rejects, whereas positive stages accept neutral application). A
stage-erased failure claim would therefore be wrong. Constructing histories
from actual stage-indexed executions remains an external theorem first;
internal admission/resources remain separate.

## Literal application clauses

Write `And` literally; never rewrite `And b true` to arbitrary `b`.
Independent local traces are inputs, not whole output checks.

1. **Neutral:** A(f,a,alpha), N(u,du,beta) yield
   `AP(f,NAtomic a,alpha, u,du,beta, NAtomic(AApplication a du), And alpha beta)`.
   The worker itself returns without checking either input.
2. **Lambda:** N(A,da,alpha), N(u,du,beta), raw
   `Subst0(u,body,v)` and recursive
   `HN(0,u,du,beta, body,db, v,q,epsilon)` yield
   `AP(lam A body,NLambda da db,And alpha true,
       u,du,beta, NExpand(WBeta da du)q,
       And(And alpha beta)epsilon)`.
   Successful substitution reconstructs body checking at true. This fact
   extends structurally to substitution with *any* application callback:
   callback success is irrelevant to its original source-check argument.
   Prove that small external generalization rather than assume it.
3. **Expansion:** W(f,w,g,omega), N(u,du,beta), recursive
   `AP(g,q,alpha, u,du,beta, d,epsilon)` yield
   `AP(f,NExpand w q,And omega alpha,
       u,du,beta, NExpand(WFunction w)d,And omega epsilon)`.
   W records the actual witness_target; no normalization premise is added.

The independent argument trace in all three clauses is deliberate: the lambda
output fold needs both argument checking and the recursive HN output. A single
opened HN endpoint supplies only one. Retaining an independent *input* trace
avoids packing two rank-four checking predicates into a higher-rank motive.

## One genuinely needed refinement to the suggested low package

`GP(And alpha beta,epsilon)` alone gives canonicality of the conjunction, not
of its two components. Expansion must rebuild `Can2(And omega alpha)`;
`Can2(And alpha beta)` cannot supply `Can2 alpha` for arbitrary inhabitants.
Use the same already-tested shared-algebra technique, flattened to three guards:

```
APPack(alpha,beta,epsilon) :=
  Pi Q:(Bool -> U2). Q true -> Q false ->
  Pi R:U2.
    (Q alpha -> Q beta -> Q epsilon ->
       (Holds(And alpha beta) -> Holds epsilon) -> R) -> R.
```

All four payload types have sort2, the continuation sort3, and this package
sort4. The component guards and map project by the same opened-Q/constant-
Unit2 construction as GP4. This rank calculation is a design, not a newly
checked program. Keep substitution's existing two-guard `GP(c,e)`.

In the new atomic normal-head callback, recursive HM and HN give
`GP(c,alpha)` and `GP(c,beta)`; their conjunction gives
`GP(c,And alpha beta)`. Compose its map with APPack's map and retain its
source guard and APPack's output guard to obtain `GP(c,epsilon)`.
Lambda and expansion use the existing guarded conjunction introductions and
eliminations at their *literal parenthesized answers*. No Boolean eta,
checking-trace uniqueness, or equality of independent witnesses is required.

## Checking/operation endpoints and the decisive boundary

Use separate folds for function-source, argument and output checking. Open
all three checking algebras first, with motives of sort4. For the
function-source fold, HN contributes its source endpoint; for the output
fold, HN contributes its output endpoint. App's local annotation/argument/W
traces supply the other premises. Thus no fold simultaneously packages
multiple opened rank-four checking endpoints.

The source-operation fold for substitution uses a trivial inhabited sort4
motive for AP: in its new callback case the actual substituted subject is
already `app(f',u')`, obtained from the two substitution children. AP changes
its normalization certificate, not that subject. The W-target square remains
the existing explicit raw-operation boundary.

Callback child answer indices must match the AP input indices *literally*.
For standard finite realizations, external Boolean computation can normalize
conjunctions of canonical points and reconstruct the same indices. Do not
claim a native adapter from arbitrary separate old substitution/checking
witnesses with unrelated Boolean representatives. No such generic coherence
is needed for the proposed joint graph's conditional safety.

The smallest decisive next proof is the five-family successful-history
checking/low-safety theorem with these three application clauses and the one
new substitution callback, followed by all-stage standard realization for
actual workers with independent function/argument checking traces for
application and a replacement trace for substitution. Raw application success
alone does not supply those traces: its neutral branch can return on malformed
unchecked inputs. Derive the complete family's ranks from its actual fields;
do not assume previous U18/U19 declarations transfer automatically. An old
stage-zero history can be embedded by opening the new algebras before its
existing fold, rather than storing that entire old history as a new guard.

Reverse agreement of an arbitrary finite stage-erased history with *some*
actual stage is a distinct optional theorem: it needs monotonicity of
successful worker outputs across stages and a finite stage assignment
(maximum at ordinary branches, successor at lambda). No such theorem or
runtime bound is assumed here.
