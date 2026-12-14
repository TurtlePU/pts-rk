# Next native duplication contract (read-only design, 2026-10-30)

No source edits accompany this design. The joint fresh audit is running on the frozen candidate. This is a proposed next proof, not an accepted result.

## First scope: the already checked variable-head rule

Use the literal source `app (lam ann (app (app (var (succ j)) (var 0)) (var 0))) u` and output `app (app (var j) u) u`, exactly as `ResourceTypingBeta.dup_redex/dup_contractum` and `ResourceAnalysisBeta`. This is the variable-head specialization. The original annotated source beta theorem is already proved. The more general head `k` requires a genuine Analysis weakening theorem and source-shift witness; it must not be silently inferred from this specialization.

Write `An_s(m,d,G,T,p)` for the native Analysis fibre; `Arg_s(u,As,ds,G,p)` for the native argument fibre. Indices `m,d,G,T` are C1 terms, while `p:E` is an actual residual program. Neither relation asserts that its residual holds. Fix:

* one literal source operand `u`, two proof operands `d1,d2`;
* independently indexed resource operands `A,B,R` (no equality or inequality requirement), with `F = [A] => ([B] => R)` built using the existing literal C1 constructors;
* child evidence `h1 : An_s(u,d1,G,T,p)` and `h2 : An_s(u,d2,D,U,q)`;
* the exact variable-number operands `j,jplus` with actual native Num/Pos/Succ evidence;
* annotation `ann`, retained literally in the input source;
* any independent context/comparison/generation evidence listed below.

The construction must retain `d1` and `d2` separately, even if their codes or types happen to coincide. It must use the SAME term `u` in both children. It never recursively analyses either recovered `u` proof during contraction/expansion.

The literal proof endpoints are `Raw.input A B (Raw.variable F) d1 d2` and `Raw.output (Raw.variable F) d1 d2`. Reuse `ResourceOccurrenceRaw.first_input_origin/second_input_origin` and `first_origin/second_origin`: their lookup equations, disjointness and `inverse_preserves_occurrences` already distinguish positions even when the subtrees are equal. Native endpoint witnesses can be paired with the existing generated occurrence frame only after supplying its needed payload generation. That frame does not imply resource acceptance or native Analysis inversion. The source occurrence paths `[Left;Right]` and `[Right]` observe the SAME original term `u`, while the proof occurrence paths retain the two distinct witnesses `d1,d2`.

## Concrete finite constructor theorem, before arbitrary inversion

An implementable first module constructs BOTH graphs from the supplied two child graphs and an independent operation frame. Its outputs are concrete terms `hin,hout`, at literal source/proof/context/type/residual indices. The operation frame is not allowed to contain either endpoint Analysis graph, output Valid, output generation, or a validity-transport function.

The four comparison operands must remain explicit:

1. `(T,A)` with actual Zip/Trace program `zTA,bTA`;
2. `(U,B)` with actual Zip/Trace program `zUB,bUB`;
3. `(A,A)` with actual Zip/Trace program `zAA,bAA`;
4. `(B,B)` with actual Zip/Trace program `zBB,bBB`.

Every comparison field is the existing independently typed native operational Trace at those literal operands. In particular, `bAA` and `bBB` are NOT replaced by true, and no `Same bAA true` or `Holds bAA` field is permitted as an unproved assumption. Standard raw quotations already supply all four traces by `ResourceComparisonRealization.witness_typed`.

Let `TA = Leaf(TypeCheck A)`, `TB = Leaf(TypeCheck B)`, `TF = Leaf(TypeCheck F)`, and `TrueE = Leaf true`. Define

```
a1 = Both p (Leaf bTA)
a2 = Both q (Leaf bUB)
rA = Both (Both TA (Leaf bAA)) TrueE
rB = Both (Both TB (Leaf bBB)) TrueE
Pin  = Both (Both (Both TF rA) rB) (Both a1 (Both a2 TrueE))
Pout = Both (Both TF (Both a1 TrueE)) (Both a2 TrueE)
```

These are exactly the six-rule native residual shapes, before any Boolean simplification. Build the input lambda body from its three variable graphs, singleton argument graphs and two applications; use Bound/Outer for the abstraction; use the two supplied `u` analyses only in the outer two-element argument graph. Build the output by the two singleton argument graphs and the two applications. Both can be built even when type checks or comparisons are false.

This is a finite, genuine constructor theorem, not yet a theorem extracting its child evidence from an arbitrary endpoint inhabitant.

## Exact context diagram and binder operations

The fixed body context is

```
Kbody = [(jplus,F); (zero,A); (zero,B)].
```

Bound must construct `[A,B]`; Outer must construct `[(j,F)]`. Their finite native derivations use Bound-zero twice, Bound-positive for `jplus`, Outer-zero twice, and Outer-successor with the supplied Succ(j,jplus). The source index shift is not a resource-type shift: `F,A,B,R` remain the same literal raw resource operands.

Choose an actual independent `Append G D H` witness. Both final contexts can be the SAME literal C1 term `Cons j F H`. This avoids needing an existential native associativity output:

* input two-element argument graph uses `Append G D H`;
* output first application uses `Append [(j,F)] G (Cons j F G)`;
* output final application uses `Append (Cons j F G) D (Cons j F H)`, obtained by one Append-cons from the supplied `Append G D H`;
* the input outer application uses `Append [(j,F)] H (Cons j F H)`.

Singleton argument graphs additionally need right-unit append `Append G Nil G` and `Append D Nil D`. These can be proved from actual ContextForm evidence by opening the target Append algebra before folding the ContextForm witness. The target data index is already fixed, so no data-valued existential is required.

The first constructor frame should list `Ctx G`, `Ctx D`, `Ctx H` and `Append G D H` explicitly, or derive Ctx H from the actual append witness plus input context evidence. These are operational shape premises, not resource validity. They must eventually be supplied/derived, not called automatic consequences of arbitrary child graph inhabitants without proof. For standard quotations, the existing context realization supplies them all. A separate generic Analysis-to-ContextForm projection may remove redundant context premises, using output-algebra opening because ContextForm has fibre8 while Analysis uses motive4.

## Generation, numbers, and source scope

C1 typing alone is not Gen4. Source Scope through `Down` alone is not C1 Gen4 either. The finite construction directly needs:

* Gen4(A), Gen4(B), and enough generation to construct Gen4(F) (e.g. Gen4(R) plus the previous two);
* Gen4(ann) for the abstraction constructor;
* Gen4(u) for the nil argument constructors;
* Num(j), Num(jplus), Pos(jplus), and Succ(j,jplus), using actual lower binary-operation traces;
* additional Gen4(j), Gen4(d1), Gen4(d2), etc. only if the module also promises generation of the assembled source/proof occurrence frames. Such output generation must be constructed from these inputs, not assumed.

All of these inputs have unconditional standard-raw realization. A theorem deriving any of them from arbitrary Analysis/Trace inhabitants would be a separate theorem. The term “Gen1” should not hide a rank change: the current C1 generation witness is the fixed Gen4 family (fibre6), not a lower carrier fold with stronger unproved elimination.

Source scope is separate from the operational graph. For standard sources use original `j:Fin n` and `ann,u:Term nat n`, yielding the already checked source beta step and Scope witnesses. An arbitrary-native-index variant needs explicit coindexed scope and numeral provenance, including the bound `j<n`; otherwise even a genuine operational graph need not encode an original scoped source. Existing nested-binder capture-avoidance/source-shift results are source facts; they do not by themselves provide Analysis weakening across an arbitrary head `k`.

## Validity directions are genuinely different

From the actual graph/trace evidence one can derive the low Can2 guards of the residual Booleans by the accepted native guards. Given the displayed Pin/Pout shapes, forward `Valid Pin -> Valid Pout` is conjunction projection/reassembly and does not need a self-comparison-truth premise.

Inverse `Valid Pout -> Valid Pin` additionally requires CONSTRUCTED facts:

* TypeCheck(F) validity yields TypeCheck(A) and TypeCheck(B) validity, by the actual non-idempotent type automaton's constructor decomposition and its generation guards;
* the ACTUAL self-comparison programs satisfy the required truth/equality observation. The present arbitrary comparison guard establishes Can2(b), not reflexivity correctness. An arbitrary supplied `Trace(A,A,z,b)` is not an accepted theorem that b is true.

For standard raw quotations, self-comparison truth is already externally proved via `result_beta` and `code_eqb A A=true`, then can be used by original native conversion. This supplies a standard-quotation inverse-transport result. Uniform arbitrary-native reflexive comparison correctness still needs its own proof/operational driver. Do not promote the existing residual wiring, whose self-comparisons were specialized to true, to that missing theorem.

A constructive alternative is to choose the self-comparison traces through a new proved reflexive constructor/driver, rather than accept arbitrary traces and prove their functionality. It must retain the SAME native operand at both indices and derive the truth observation from actual generation/operational evidence. Its rank and output-algebra opening still need checking; neither a bare Can2 guard nor caller-supplied self-comparison truth closes this obligation.

## Arbitrary proof inversion is a second, stronger gate

The currently accepted external `duplicate_input_components` and `duplicate_output_components` recover the two immediate child analyses by the actual reference checker equations, without recursion into either child. They do not invert arbitrary native Church graph inhabitants.

A theorem taking ONLY `h : An_s(output, fixedOutputProof, H, R, p)` and returning literal `G,T,p1,D,U,p2,h1,h2` plus the reconstructed input graph needs a native finite-spine inversion/view theorem. The native graph's motive4 cannot simply be instantiated with an existential package containing fibre12 child graph proofs. Its indexed shape equations and context/residual equalities also cannot be assumed from raw C1 typing. Output-algebra opening, appropriate low observations, and an independently built occurrence/view frame are plausible ingredients, but their adequacy from arbitrary h must be proved.

Thus distinguish explicitly:

1. checked standard raw coverage and external finite inversion (now available);
2. a uniform finite native assembler from explicit same-u children and independent operation/generation frame (next concrete theorem);
3. forward validity transport for its actual residuals;
4. inverse validity transport after actual self-comparison correctness;
5. arbitrary endpoint-proof inversion/transform (not supplied by1–4).

No final statement should call2 a general inverse extraction theorem or call1 native no-junk.
