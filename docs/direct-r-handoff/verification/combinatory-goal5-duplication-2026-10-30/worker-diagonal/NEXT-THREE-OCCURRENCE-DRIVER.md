# Next exact gate: three occurrences, one binder

Read-only design, not an implementation or acceptance claim. Prior proof bytes remain frozen. This refines NEXT-RESOURCE-SUBSTITUTION.md to one test and one driver interface.

## Literal test and indices

Use original annotated Syntax.Term, with `j : Fin n`, `ann,u : Term nat n`. Let `x=v0` in the outer body and use original `shift` below binders:

```
M = ((var(fsucc j) x) (lam x (var(fsucc fzero)))) x
redex = app(lam ann M)u
out = ((var j u) (lam u (shift u)))u
```

Required original theorem: `subst M u = out`, hence the literal annotated beta step. There are **four syntactic replacement sites**: three computational/resource occurrences and the inner annotation `x`. Resource Analysis ignores that annotation; native source assembly must nevertheless retain and transform it exactly. Neither Gen nor Scope licenses replacing it by a normal form.

Write `L(B)=arrow nil B`, `F=[A]⇒([L(B)]⇒([C]⇒R))`. With `one` and `three` the literal resource lists:

```
dbody = (((rvar F @ one(rvar A)) @ one(rabs(rvar B))) @ one(rvar C))
din   = rabs(dbody) @ three(d1,d2,d3)
dout  = (((rvar F @ one(d1)) @ one(rabs(d2))) @ one(d3))
```

Here `@` denotes the existing `rapp` constructor, not a new primitive. Common result context/type are `Cons j F H` and `R`. The three occurrence slots retain distinct IDs even when their raw proofs or types coincide. Semantic target paths are `Left.Left.Right`, `Left.Right.LambdaBody`, and `Right`; the annotation site is `Left.Right.LambdaAnnotation`. The observer must account for the increased scope at LambdaBody, rather than return every observation in `Term n`.

## Minimal operational inputs

All raw indices below are C1; residuals p1,p2,p3 are the existing E:U3. Standard external inputs use the corresponding literal quotations.

| Inputs | Meaning |
| --- | --- |
| selected,n,j,jplus,ann,u,A,B,C,R,d1,d2,d3,G1,G2,G3,H12,H23,H,shifted_u,upG2,T1,T2,T3,p1,p2,p3 | Exact independent data, not acceptance |
| Num/Succ/Scope and Gen ann,u,R | Appropriate independent numeral/source guards; Scope remains separate from Analysis |
| h1,h3 | Actual `Analysis(selected,u,di,Gi,Ti,pi)` for slots1/3 |
| middle lift driver | Constructs BOTH `Analysis(selected,u,d2,G2,T2,p2)` and `Analysis(selected,shifted_u,d2,upG2,T2,p2)`; no shifted Analysis field |
| ordered context operations | Append(G2,G3,H23), Append(G1,H23,H), Append(G1,G2,H12), Append(H12,G3,H); unit/head-prefix instances are constructed |
| shift-context operations | Actual ordered `upG2=map successor G2`, Bound(upG2,nil), Outer(upG2,G2), with no exchange/idempotence |
| three comparisons | Actual Trace(T1,A,z1,b1), Trace(T2,B,z2,b2), Trace(T3,C,z3,b3) |
| three diagonals | D(A,zAA), D(B,zBB), D(C,zCC); construct D(L(B),zLL) from D(B) and literal atom/pair rules |

The middle lift driver is NEW substantive work. Its independent mutually recursive Analysis/Arguments-shaped clauses retain source, unchanged proof code, cutoff, ordered contexts, resource type and the SAME residual. Variable clauses use actual index-renaming operations; lambda clauses raise the cutoff, transform annotations with a source-operation trace, and preserve Bound/Outer by proved context operations; application/list clauses carry both ordered append operations. No clause contains the target Analysis or its validity. Consumers construct both graphs and the C1 generation evidence for shifted_u needed by generated nil-argument rules. A C2 renaming witness between Down u and Down shifted_u alone does NOT provide that C1 generation evidence; the independent C1 constructor traversal must construct it. Do not add target Gen as a driver acceptance field. Standard coverage builds this driver structurally from the external Analysis derivation. Native consumers inspect this explicitly supplied driver, not an arbitrary Analysis inhabitant or a subproof extracted from the contractum.

The substitution traversal itself has application, singleton/list and binder nodes, with three labelled hole leaves. Its constructors determine the literal input/output indices above. The inner binder's annotation rule is the exact `x↦u` rule for this first test; do not claim arbitrary annotation substitution until the independent full source-operation interface is connected. The hole at depth1 uses the middle lift driver's constructed result, kept opaque by subsequent application/binder assembly.

## A necessary comparison wrapper

The middle target lambda infers `L(T2)`, while k expects `L(B)`. Source argument checking uses b2 for `(T2,B)`; target checking must use an independently constructed trace for `(L(T2),L(B))`.

From the supplied Trace(T2,B,z2,b2), build two pair-trace layers and the fixed equal-atom traces for TPi and GEmpty. The output Boolean is literally

```
bwrap = And(Test TPi (Atom TPi), And(Test GEmpty (Atom GEmpty), b2)).
```

Derive its Can2 and both `Holds b2 ↔ Holds bwrap` maps from the actual true-prefix programs and Can2 b2. Do NOT infer `b2=oldCompare(T2,B,z2)` for an arbitrary native Trace. Agreement with the old comparison compiler is a STANDARD-QUOTATION theorem, obtained from the existing result agreement plus the constructed pair Zip operations. This distinction is required even when both residuals reject.

## Required outputs and validity contract

Construct both exact Analysis graphs and their canonicality guards. Neither graph, output generation nor output validity is an input. Source Pin has the three body variable type checks and diagonals A/L(B)/C, followed by the three original argument residuals. Target Pout retains p1,p2,p3 and uses comparisons b1/bwrap/b3. The source/target residuals need not be syntactically equal.

Construct both low-validity maps for these exact Pin/Pout. Reverse transport projects Type.Valid(F), derives Type.Valid(A/B/C) by actual nested arrow/list elimination, and restores the three missing type and three diagonal conjuncts. Diagonal truth comes from the driver evidence; the middle comparison uses the wrapper maps. No successful-output assumption is allowed except the ordinary domain of the reverse validity function.

This is construction from a supplied structural driver. It is NOT extraction of that driver, of d1/d2/d3, or of their analyses from an arbitrary native contractum proof. Structural inverse observers may recover the labelled raw slots from an accepted RAW driver; they must not recursively inspect recovered argument derivations.

## Rank check first

Gen4 cannot directly eliminate to Analysis fibre12, or to a package containing it. For a straightforward prototype, give the NEW driver an exact-rank12 recursive motive and make separate consumers for each endpoint graph. Do not package both graphs in a purported U12 existential. A lower-rank validity result can be padded by an explicitly typed `Unit11→result` and then applied to its inhabitant; this is a construction to check, not cumulativity.

If all independent clause guards have rank at most r, a syntactic upper-bound target for this encoding is `max(14,r+2)` for the Church driver fibre (recursive motive12 plus method quantifiers). Existing InternalRenaming has fibre16 and InternalReplacement fibre20; importing their proofs as clause fields therefore requires checking bounds at least18/22, not advertising another rank7/12 interface. Opening the output Analysis algebra is an alternative optimization only after its exact dependent motive is formed. Keep Scope coindexed separately. First implementation checkpoint is actual original formation/constructor typing for one variable/lambda driver pair; no rank claim is accepted from this estimate alone.

## Tests that must break bad designs

1. `u=var0`: the inner body is var1 and its annotation var0; capture or leaving annotation x untouched must fail literal original substitution equality.
2. Three identical raw proof codes with distinct labelled occurrences: no deduplication. Use distinct G1/G2/G3 entries and verify both append parenthesizations give the same ORDERED H.
3. `T2≠B`, including malformed codes: output comparison is L(T2) vs L(B); no replacement by true, and rejection must agree. Supply a present Analysis with false residual, not just successful typing examples.
4. An arbitrary native child Trace is not granted old-comparator coherence. Wrapped validity must follow from literal AND construction alone.
5. Malformed source/proof/list shapes: external driver checking returns failure, separately from a present driver whose residual is false. Standard coverage is all accepted raw drivers plus an explicit failure characterization, not a native total parser claim.
6. Erasing binder/zero-hole branch: retain source annotation and raw u generation/scope, require no resource analysis of erased u. Do not force the middle positive-use driver on this branch.
7. Remove the lift driver and attempt to derive shifted Analysis from raw Gen/Scope alone: this should fail. Accepting it would conceal the main missing theorem.

Suggested first proof files: an external `ResourceAnalysisShift` specification/coverage, a native structural lift driver with constructors and output consumers, and a small empty-arrow comparison wrapper. Only then assemble the recursive three-hole driver and its standard correspondence. No source edits or checks were performed for this design.
