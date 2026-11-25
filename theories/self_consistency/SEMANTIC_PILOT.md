# Semantic invariant pilot: results and blocking obligations

Status, 24 October 2026: **M1 and M2 are incomplete.** The direct
function-space candidate is refuted at its required fixed-rank interface.
The conversion pilot has a useful stronger invariant and actual internal
algebra laws, but not an internal beta-step/strip proof. These are precise
boundaries of candidate constructions, not impossibility of uniform BS.

## What the application test rules out

[ApplicationInvariantPilot.v](ApplicationInvariantPilot.v) proves, for the
original annotated syntax and typing:

- In context `x:U0`, substitution of `U0:U0` sends the variable `x:U0` to
  `U0`. Its sort-head observation changes. The originally typed beta step
  `(λx:U0.x) U0 → U0` also changes that observation. Head observations can
  support a normal-form contradiction, but are not a preserved source invariant.
- `δ = λx:U0.x x` is beta-normal, while `δ δ` has no normal reduct. The
  theorem proves all its reductions stay at the same looping term, not just
  existence of an infinite reduction path. Here δ is NOT claimed typable:
  the example refutes application closure from normality alone, not the
  original typed normalization theorem.
- For raw carrier `C:U2` and semantic fibers `P(u):Ua`, `Q(u):Ub`, the
  literal reducibility clause

  $$\Pi u:C.\;P(u)\to Q(u)$$

  has exact original rank `max(3,a+1,b)`. In particular `a=b=r` cannot
  produce a fiber of rank r. The checked iterated-product family exceeds
  every fixed rank. Thus choosing a larger constant does not repair this
  interpretation of arbitrarily nested source products.
- Ordinary double-negation raises a fiber's rank by two. Replacing Q by
  `(Q→Bottom)→Bottom` yields `max(3,a+1,b+2)`, not a uniform-rank escape.
  This is a rank test of that literal type expression, not a CPS translation
  or a no-go theorem for all continuation representations.

These results rule out two concrete candidate invariants. They do not rule
out representing semantic values by fixed-carrier syntax or finite tables.

## Conversion: a stronger candidate and its exact scope

[ConversionInvariantPilot.v](ConversionInvariantPilot.v) distinguishes:

$$
E(a,b) := \forall u,v.\;\operatorname{NormTo}(a,u)\to
 \operatorname{NormTo}(b,v)\to u=v
$$

from bidirectional transport of an existing normal reduct:

$$
\begin{aligned}
F(a,b)&:=\Pi n:C.\;\mathrm{NF}(n)\to
   \mathrm{Down}(a,n)\to\mathrm{Down}(b,n),\\
\mathrm{Bi}(a,b)&:=F(a,b)\mathbin{\&}F(b,a).
\end{aligned}
$$

E is not transitive: `E(U0,Ω)` and `E(Ω,U1)` are vacuous, while `E(U0,U1)`
is false. No accepted source conversion between those sorts is asserted.
Bi is reflexive, symmetric and transitive. Original untyped confluence
proves that beta conversion implies Bi. The new native proof also follows
the independent `EqualityCode` constructors and their exact checked
transitivity junction. It never assumes typing or strong normalization of
an intermediate term. These are Rocq metatheorems, not internal PTS strip
or normalization inhabitants.

[InternalNormalTransport.v](InternalNormalTransport.v) supplies actual
closed original-PTS terms with internally bound parameters

$$C:U_2,\qquad\mathrm{NF}:C\to U_1,
\qquad\mathrm{Down}:C\to C\to U_4.$$

For this exact interface, F has rank 5. The Church pair Bi has rank 7;
its reflexivity term's full type has rank 7, and symmetry, transitivity
and forward projection have full-type rank 8. The latter terms open the
result pair algebra before eliminating the inputs: no elimination of a
rank-seven pair at an impermissibly high result sort is used.

NF and Down here are abstract predicate parameters. Their concrete syntax,
independent generation and source adequacy are NOT supplied by these laws.
The general rank calculation is
`f=max(3,ν+1,δ+1)`, with F at f and its Church pair at f+2; only the displayed
ν=1, δ=4 instance is certified by this new internal module.

The missing beta case is an actual internal strip construction, schematically

$$
\Pi a,b,n:C.\;\mathrm{Step}_{hi}(a,b)\to\mathrm{NF}(n)\to
 \mathrm{Down}_{lo}(a,n)\to\mathrm{Down}_{lo}(b,n).
$$

Literal step provenance must be retained, including substitution and every
annotated binder context. Bi alone is not a general contextual congruence.
For example, both Ω and `T=λx:U0.x Ω` have no normal reduct, so Bi relates
them vacuously; with `K=λz:U0.U0`, `T K → K Ω → U0`, whereas `Ω K` has no
normal reduct. This explanatory contextual example is pen-and-paper only;
the simpler failure of E-transitivity is kernel-checked.

Resources must bound the generated strip/join paths and substitution
duplication. A budget for an input path is not even automatically sufficient
for prepending a step. No same-budget closure or general internal confluence
is claimed by the pilot.

## The remaining coded single-substitution candidate

A source predicate `Der_R(G,t,A)` should encode independent original rule
derivations, with data operations and exact endpoints, not native typing as
a field. Fix Γ,A,u and a derivation of `Γ⊢u:A`. For a raw extension Δ, the
candidate transformation is

$$
\operatorname{Der}_R(\Gamma,A,\Delta;t;B)\longrightarrow
\operatorname{Der}_s(\Gamma,\Delta[u];t[u];B[u]).
$$

Opening the output Church algebra `P:Judgment→Us` first allows the substituted
argument's derivation to be captured outside the source induction. Raw
extension/provenance data can replace a general semantic-environment
callback. With functional substitution endpoints and an extension guard
of rank k, a proposed motive has rank `max(3,k+1,s)`. This is a partial
formation calculation, NOT a fully constructed source invariant.

The six source branches require:

| Branch | Actual remaining work |
| --- | --- |
| Sort | Substitution preserves the literal sort; use the sort handler. |
| Variable | Construct weakening of the captured argument proof at the cut; otherwise prove exact lookup/substitution commutation. Scope alone is insufficient. |
| Product | Align both transformed contexts under the binder; preserve the source rank equation. |
| Abstraction | Retain and transform the literal annotation and its sorting proof. |
| Application | Construct the substitution-composition conversion below, with target type formation. |
| Conversion | Construct substitution of the equality certificate; the transformed target sorting premise is already an induction output. |

In the application branch, the two child results and the original application
handler give the result type `(Sub⁺ B)[Sub u]`. The desired type is
`Sub(B[u])`. The exact missing operation must construct an annotated
equality/conversion witness between them:

$$\operatorname{Sub}(B[u])\simeq
  (\operatorname{Sub}^{+}B)[\operatorname{Sub}u].$$

If this witness is passed to the original conversion handler, the desired
target type also needs a sorting derivation. The original application
constructor has no explicit result-type sorting premise; deriving it is
substantive, not an automatically available induction hypothesis. Native
`replace_subst` and standard replacement quotation establish agreement
externally, not this internal arbitrary-input construction.

There is a concrete obstacle to the naive same-level proof. Existing
replacement fibers have rank 20 and eliminate at motive rank 12. Quantifying
one inside the source motive forces that motive to rank at least 21, whereas
its arbitrary high-rank P-transport cannot be derived by the rank-12
eliminator. Low-rank `Same` cannot silently be upgraded. Raising both graph
and motive together repeats the graph-premise cycle already proved in
`InvariantObstructions`.

This does not establish impossibility of the single-cut theorem. Remaining
escapes are explicit:

1. Stratify higher-source/lower-target derivations, `Der_R→Der_s`, so a
   lower-rank target observation can fit the existing operation eliminators.
2. Construct low-rank equality certificates as DATA for the original source
   conversion handler, rather than transport arbitrary P directly.
3. Use a joint source/target operation graph with shared endpoints, avoiding
   coherence between arbitrary separately supplied replacement outputs.

None is a completed internal theorem. A single stratified transformation
also does not yet support repeated normalization: output derivations must
be revalidated at the higher level, or a whole-history invariant must avoid
that replenishment requirement. Independent structural capacities may not
assert such revalidation, successful normalization or semantic soundness.

## Stopping point and next decision

The direct functional M1 candidate is **formally blocked**, and its
normality-only weakening fails the M2 application test. We therefore stop
before claiming either milestone complete. The concrete coded alternatives
above are not ruled out. The next proof attempt should choose one of them
and target the displayed annotated substitution-composition witness plus
target formation, with exact source/output levels; another generic consumer
would not discharge this obligation.

For conversion, the next substantive proof is internal strip with independent
source-step provenance. The checked Bi algebra does not supply it. For the
later normalization iteration, reuse the native greedy-descent blueprint,
but separately prove internal certificate preservation, rank descent and
capacity for transformed proof payload—not merely bounds on raw terms.

Fresh verification of the three new modules and all 56 public endpoints is
recorded in [COMMANDS.md](../../docs/direct-r-handoff/verification/self-consistency-semantic-pilot-2026-10-24/COMMANDS.md).
No uniform BS or internal consistency result follows from this pilot.
