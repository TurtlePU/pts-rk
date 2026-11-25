# Exact forward compilation from original typing

29 October 2026. Five new modules, held in `frozen-forward5/`; no live proof
source or source rule was changed. `frozen-forward5.json` records exact hashes
and all 395 project dependencies, which match live sources byte for byte.

The new result is unconditional in the accepted Agda development:

```
CombinatoryOriginalForwardTyping.closed :
  Native.Typ Native.empty t A → ∥ Program t A ∥
```

`Program t A` contains an actual `CatalogueSource.Code 0`, ORIGINAL
`Native.Typ empty (expand code) A`, complete annotation coherence, and the
forward reduction `Steps (expand code) t`. Both endpoints retain the original
lambda annotations. `judgment` additionally supplies a forward program for
`A`, typed at its actual universe rank. Neither theorem merely states beta
convertibility.

The constructive structural lemma is `CombinatoryOriginalForward.forward`.
It takes an actual original graph and a represented context/environment path.
Its five cases recurse only on the graph's actual children. Abstraction uses
the literal domain/body induction witnesses, the existing typed compiler,
and its forward image theorem. Product uses that same body compiler and P2.
Application retains both subject induction witnesses and chooses metadata
using the separately established source representability theorem; there is
no recursive call on a generated classifier. Frame paths change only source
values and environments. They do not alter the raw term endpoint.

For the closed corollary, the actual original-typing quotation comes from
`CombinatoryOriginalOperationComparison` instantiated by the checked
`NativeStrongOperations` and `NativeStrongReadout`. The structural
`Realizes` soundness theorem constructs raw original typing and coherence.
Original type stability and regularity then convert that already constructed
raw typing to the exact input classifier. No backwards subject-reduction or
backwards beta-typing argument is used. The source interpretation includes
the previously accepted represented-equality law; this result introduces no
additional source equation or assumption.

Pinned incremental checks use Agda 2.8.0, Cubical v0.9, `--safe`, and unchanged
180-second/3-GiB feedback limits, with byte-matching accepted final782
interfaces. Check08 passed in 3.398 seconds (structural theorem); check11
passed in 6.982 seconds (closed theorem and classifier program), both with
zero warnings. Commands, source hashes, timestamps, outputs and all failures
are retained. Earlier failures were parser errors, explicit-index metas, a
P-prefix arity arithmetic error, an empty-environment path, and a rejected
indexed empty-context match. The final empty-context helper eliminates a
general context into a separate arity-indexed result family and has no
unsupported indexed-match warning. No full native-core check was repeated.

This is a real alternative to invoking the missing measured H+ deduction
inside the forward compilation stage. It is NOT yet the literal goal4
completeness theorem: its output alphabet is the accepted Agda catalogue
(including classifier and stage atoms). Genuine typed replacements in the
literal 61-shape catalogue, and the exact Hilbert backend theorem, remain to
be constructed. The Rocq `CatalogueCompact.Derives` theorem and the full MM0
correspondence cannot be inferred merely from the existence of this Agda
result. Normal-catalogue readback typing also cannot replace the missing raw
replacement typing by backwards beta conversion.

## Installation and literal-style Hilbert bridge

The frozen five modules were installed with five Everything imports. The exact
live snapshot passed bounded check12 in 7.205 seconds, zero warnings. All 782
previous proof modules remained unchanged; all 787 resulting source hashes
were rechecked after retrieval. `installation.json` records the source delta.

Two additional modules are frozen separately in `frozen-hilbert2/` and are not
included in that installation record. `NativeApplicativeHilbert` defines the
same six closed Hilbert inference rules as Rocq `Hilbert.v`, over specified
atomic subjects/classifiers. Its atomic soundness certificates are original
native typings, not an arbitrary native-typing inference rule. Structural
reflection of native-typed actual applicative codes, exact sort recovery,
forward-program recovery, and native soundness are proved. A separate
`Replacement.Atomic` record contains, for each source atom, a target ordinary
code, its original native typing at the source atom's declared classifier,
and a forward reduction to the literal source atom. Typing preservation and
forward reduction for arbitrary actual applicative programs are derived
structurally from these atomic certificates.

`CombinatoryForwardHilbert.Into.complete` composes that replacement theorem
with the unconditional original compiler. Its only remaining target-specific
input is the finite atomic replacement record. It does not assume the desired
Hilbert theorem or an arbitrary source translation. This record still needs
an actual literal61/66 instance. The generic theorem alone is not advertised
as the final literal-catalogue or MM0 result.

Checks15/17 passed in 1.278/7.691 seconds, respectively, with no warnings and
unchanged safe feedback limits. Earlier checks13/14/16 retain one unavailable
helper-name error and explicit-code inference metas. Exact sources and all
400 live-matching dependencies are in `frozen-hilbert2.json`.


The two Hilbert modules were subsequently installed with two Everything imports.
The exact live789 snapshot passed bounded check18 in 7.251 seconds, zero
warnings. All 787 previous proof files remained unchanged, and all 789 resulting
source hashes were compared after retrieval. `installation-hilbert2.json` records
this second controlled installation; it is incremental evidence, not a fresh
whole-development acceptance.

A separate held helper, `frozen-template-operations1/`, proves source-realized
weakening, newest-variable typing, a universe-variable type, and the literal
canonical template's universe-family application. Check19 passed in 2.477
seconds, zero warnings, with 78 live-matching dependencies. It is not installed
and does not claim typing of every CanonicalStages template. The subsequent
runtime dependency audit found self-occurrences in the problematic stage
programs, so proving their raw typing would not alone eliminate their atoms
from the literal target alphabet. The broader template proof was therefore
paused; all its actual checked work is this one small helper.

## Literal polymorphic arrow — 30 October 2026

Check43: pinned Agda 2.8.0, `--safe`, unchanged 180s/3GiB, PASS 3.137s, zero warnings. Exact command/source snapshot/log/result retained as command43/source43/check43/result43. Check41 failed only on an unresolved symbolic shift/substitution endpoint; check42 supplied the native algebra path and passed. No assumption or rule was added.

`NativeLiteralArrow.Arrow d e` exposes literal ordinary code, ORIGINAL typing at `ΠD:Ud.ΠE:Ue.U(max(suc d)e)`, exact forward reduction to `λD:Ud.λE:Ue.Πy:D.E`, and a six-rule literal Hilbert derivation (`literal`). The construction first composes three functions whose classifiers are closed literal catalogue entries, then transposes the two sort arguments with an independently typed S/K program. No general abstraction result is assumed.

Immutable coherent bundle: [frozen-literal-arrow5.json](frozen-literal-arrow5.json), five sources, 34 exact live-matching dependencies. Existing live Agda sources and Everything remain unchanged during fresh790. Full source-atom replacement and goal4 completeness remain separate obligations.

## Literal pointwise combination — 30 October 2026

Check44/45 PASS 1.911/2.312s, zero warnings, unchanged pinned safe bounds. `NativeLiteralPointwise.Apply` constructs pointwise application from k:A→E→F and q:A→E. `Binary` constructs a literal code forward-reducing exactly to λx:A.h(p x)(q x), with ORIGINAL typing from supplied originally typed A,D,E,F,h,p,q. The proof uses the finite open S template and original typed substitution; arbitrary supplied codes are not normalized. Immutable coherent six-file [bundle](frozen-literal-pointwise6.json) includes the unchanged arrow5 modules. All34 dependency bytes match the accepted include tree and live sources.

## Literal varying-codomain family — 30 October 2026

Dependent postcomposition SAFE46 1.868s; concrete varying family SAFE50 1.984s; no warnings. Check49's unconstrained scope metavariable in a closed local code was corrected by explicit Code n signatures; failure evidence is retained. NativeLiteralVaryingFamily.Instance(a,b,e,A,B,E) constructs actual literal code, ORIGINAL typing at Πx:A.Πy:B x.Ue, and exact forward reduction to λx:A.λy:B x.E x from actual A:Ua, B:A→Ub, E:A→Ue. NativeLiteralDependentComposition separately supplies exact dependent postcomposition with an actual typed classifier family F. Immutable [two-file bundle](frozen-literal-varying2.json) records all dependency hashes; no generic abstraction premise or broad completeness claim is made.

## All21 non-S domain-prefix replacements — 30 October 2026

ProductFolding52 PASS1.788s; full NonSDomains54 PASS2.386s, zero warnings. Check53 was a generated-source indentation parse error, retained. NativeLiteralNonSDomains provides K/P/I1/I6/I7/P3-certificate for all bounded domain and exposure positions (10+3+3+1+3+1=21), all numeric ranks arbitrary. Each result is the shared NativeLiteralReplacement.Program: actual closed literal code, original Typ at NativeCatalogueTelescope.declared-type, and exact forward Steps to NativeCatalogueTelescope.subject. No extension to the literal alphabet, target typing rule, or backwards subject-typing inference is used. Generic Outer/Inner product folding carries exact annotated bodies. Immutable [two-file bundle](frozen-literal-nons2.json) records the exact accepted dependency closure. S-domain cases remain separate.

## Agda literal66/61 equivalence — 30 October 2026

NativeCompactCatalogue defines exactly61 numerical constructors:9 product,7 identity,15 constant,30 substitution families. The embedded subset excludes exactly P4/P5/K12/K13/K14; subjects and classifiers are the unchanged original literal table, with original atomic Typ proved. NativeCompactEquivalence derives the five omitted axioms using only compact K1/P1 and the six independent Hilbert rules; the derivations do not invoke native typing reflection. Structural full-to-compact and compact-to-full functions preserve all six rules, and complete/conservative map truncated derivability. SAFE58 PASS1.901s, zero warnings, exact pinned limits unchanged. Check56 implicit-binder-order error and successful57 retained;58 removes an unnecessary dependency on NativeLiteralPrograms. Immutable [two-file bundle](frozen-compact-equivalence2.json). These are actual Agda proofs; no Rocq metatheorem is assumed. Original typing completeness still needs the source S-domain replacement.

## Literal polymorphic map — 30 October 2026

SAFE62 PASS3.833s/no warnings. NativeLiteralPolymorphicMap.Instance(a,b,h) constructs actual literal code with original Typ and exact forward λA:Ua.λB:(A→Ub).λx:A.h(Bx), for any supplied originally typed h:Ub→U(suc b). SortMap(a,b,c) instantiates h=I6[b,c] and gives both the unreduced-I6 endpoint and product-forward λA.λB.λx.Πy:B x.Uc. Finite source templates keep h as a variable; original typed substitution supplies the arbitrary instance without evaluating its code. First/Metadata prefixes expose the fixed S4/S11 machinery; final classifier uses actual Arrow/VaryingFamily/MapType programs. Check60's unconstrained scope of a closed PC module was corrected by explicit scope arguments in61; all failure evidence retained. Immutable [one-file bundle](frozen-polymorphic-map1.json) contains exact dependencies and accepted statements.

## Fully varying literal composition — 30 October 2026

SAFE67 PASS12.616s/no warnings. NativeLiteralVaryingComposition.Instance(u,a,d,e,X,A,D,E,f) constructs actual literal code for λx:X.λg:(A x→D x).λz:A x.f x(g z), originally typed at Πx:X.((A x→D x)→(A x→E x)). Inputs are arbitrary original-typed codes X:Uu, A:X→Ua, D:X→Ud, E:X→Ue, f:Πx:X.(D x→E x). The proof explicitly lifts S1/S4/S5/S11 and constructs four outer S applications; a finite open template is instantiated by original typed substitution. No uniform abstraction or target-typing premise is added. Check65 accepted all intermediate typed chains;66 was a generated finite-cases parenthesis parse error;67 accepts the full arbitrary-input typing and exact forward theorem. Immutable [one-file bundle](frozen-varying-composition1.json),43 exact dependency bytes checked against the accepted include closure and live sources.

## Dependent fully varying composition — 30 October 2026

SAFE72 PASS14.243s/no warnings; installed exact snapshot73 PASS14.964s with all816 hashes stable and complete unique Everything reachability. NativeLiteralDependentVaryingComposition.Instance adds the genuinely dependent E:Πx:X.Πy:Dx.Ue and f:Πx:X.Πy:Dx.E x y. It constructs exact forward λx:X.λg:(Ax→Dx).λz:Ax.f x(g z), with original classifier Πx:X.Πg:(Ax→Dx).Πz:Ax.E x(g z). The S6/S15/S16 metadata and product family are constructed from actual literal codes. Checks69/70 record a spelling error then a required generic substitution/shift endpoint transport;71 accepted every intermediate native typing;72 accepted arbitrary-input substitution. Immutable [one-file bundle](frozen-dependent-varying-composition1.json),44 exact live-matching dependencies. The separate supplied-g application check77 exhausted the unchanged3GiB heap at145.080s; it does not invalidate this accepted operator theorem and is retained for the compositional proof refactor.

## Actual dependent varying application — 30 October 2026

SAFE93 PASS14.377s/no warnings, unchanged pinned180s/3GiB. [Immutable two-file bundle](frozen-dependent-varying-apply2.json),48 exact live dependency hashes. NativeLiteralDependentVaryingFamily constructs the actual S7/prefix5 result-family code λx:X.λg:(Ax→Dx).Πz:Ax.E x(g z), with original typing and forward reduction. NativeLiteralDependentVaryingApply.Instance adds arbitrary originally typed g:Πx:X.(Ax→Dx), producing exact forward λx:X.λz:Ax.f x(g x z) at original classifier Πx:X.Πz:Ax.E x(g x z). All six arbitrary input codes use original typed substitution.

Resource failures are preserved:77 exhausted3GiB145.080s;78/81/82/87/88/91 each hit the unchanged180s limit at increasingly isolated concrete specializations. The final proof uses actual DependentApply and compositional forward paths, with generic proof-only opening/conversion lemmas. Prefix83/84 accepted input data/typing in4.254/4.348s;85 accepted domain-forward in6.182s;86 accepted the factored result-type path in6.032s;89 accepted first conversion in8.313s;90 accepted the factored function conversion in7.903s;92 accepted complete typing in10.427s. Final93 accepts the full arbitrary-input interface; its subject-forward proof checks in12ms. No checker limit, rule, code output, or theorem endpoint was weakened. The accepted result family was separated into its own substantive module to reuse the program and avoid repeating its construction. Scope errors75/79/80 and their corrections remain in exact logs.

## Closed S3 classifier metadata — 30 October 2026

SAFE94 PASS4.811s/no warnings. [One-file bundle](frozen-s-dependent-metadata1.json),43 exact live dependency hashes. NativeLiteralSDependentMetadata.Build(a,b,c,r) provides actual literal code, original typing in any wellformed original context, and exact forward λA:Ua.λB:(A→Ub).λx:A.λq:(Πy:B x.Uc).Ur. The classifier ends in U0. The proof composes I7 with I6 using the existing dependent composition and then instantiates the actual polymorphic dependent map. It needs no AppliedDVC or general abstraction premise. This is a finite S-domain ingredient, not a claim that all S-domain replacements or full goal4 are complete.

The exact dependent-application/result-family and Cmeta files were installed after the root released the Everything slot. Live-snapshot95 rechecked both application/result-family modules in29.066s;96 rechecked Cmeta in2.882s, all --safe, zero warnings. [Installation audit](installed-dependent-apply-audit.json) records retrieval and exact822/822 source/hash/reachable-import agreement. No earlier proof file changed; the two installation manifests preserve before/after hashes and Everything snapshots. The subsequent global closure remains the parent's acceptance responsibility.


## Polymorphic map operator, 30 October

NativeLiteralPolymorphicMapOperator is installed from frozen-map-operator1.json. All-rank original typing and exact forward reduction of the closed operator and its classifier family pass check109 (11.876s) and the forced live-snapshot check110 (11.643s), no warnings. All836 staged/live source hashes match and Everything has836 reachable unique project modules. The accepted operator is λA:Ua λh:(ΠF:UbΠf:F.Uc) λg:(A→Ub) λx:A.h(gx). S4/S5 final replacement assembly remains separate. Checks99/100/102/105/106 retain their180s timeouts; generic proof-only classifier/forward factoring resolves the concrete dependent type comparisons, with all data, limits and checking rules unchanged. The unused template proof parameter is discharged by a genuinely typed original inhabitant, absent from emitted literal code.

## S fourth-domain construction

`NativeLiteralSFourthMetadata` and `NativeLiteralSFourthDomain` construct the fully exposed fourth S domain from an actual typed forward literal S3 program. Metadata and both application stages are actual literal programs. The four lower exposures and S5 are not included. Unused metadata imports and an obsolete private proof were removed before the final check.

Pinned safe scratch125 passed21.410s; forced live-snapshot126 passed20.899s, no warnings, all845 source hashes unchanged and Everything imports unique/complete. Exact bundle `frozen-s-fourth1.json`; installation and audit in `installation-s-fourth1.json` and `installed-s-fourth-audit.json`. Earlier failures111–124 remain retained.

2026-10-30: all six canonical S5 raw typings and exact forward reductions are
SAFE152 (9.982791s, zero warnings), with actual Readout/compiler instantiated.
Frozen4: frozen-canonical-fifth4.json, four sources/387 live-matching dependencies.
The failed generic telescope probe151 (3GiB heap109.727s) is retained and excluded;
the finite five-domain fold is the accepted implementation. Final literal61/66
facade review is in LITERAL-COMPLETENESS-REVIEW.txt with a489-source exact hash map.
The review distinguishes Agda original-typing completeness from Rocq/MM0 internal
metatheory and untruncated proof extraction; it launches no repeated checker.
