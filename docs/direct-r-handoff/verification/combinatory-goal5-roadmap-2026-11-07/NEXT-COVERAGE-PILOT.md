# Next gate: type-sensitive source coverage

7 November 2026. **Design contract, not an implemented invariant.** The new
`ResourceHeadTermination.accepted_probe_refutes_bottom` reduces the external
probe argument to resource acceptance on the required inputs. It does not
derive that acceptance from original typing. This pilot tests that missing
connection before further worker or extractor development.

## Fix the admitted source first

Use the literal `NativeProofCodes.Certificate`, `subject`, `type`, `check`
and independent `ContextCode`/`context_check` as the provisional six-rule
source. `CertificateAdequacy.certificate_adequacy` is already the external
comparison with original `Typing.typ`; do not prove it again or treat it as
an internal soundness program. Keep annotations, original context lookup,
the product rank `max (a+1) b`, and `subst B u` in application conclusions.
Original typing does not itself certify arbitrary contexts as well formed.

This provisional source is not the exact typed-equality presentation `T^e`
in [README.tex](../../../../theories/self_consistency/README.tex). Its
`EqualityCode` permits untyped intermediate terms. For the final negative
target, it is sufficient to fix the concrete `T^e` checker/trace and prove
an **internal one-way translation** from each accepted `T^e` contradiction
trace to an accepted six-rule Bottom certificate. An internal equivalence is
not required. External erasure and external certificate adequacy alone do
not establish that implication on every internally quantified `p,w`.

## The smallest useful source test

Use the following open, dependent spine, with ordinary weakening understood
in this display and explicit in the eventual `Term nat n` definitions:

```
Gamma = A:U0, a:A, F:(Pi x:A. U0), f:(Pi x:A. F x)
T     = Pi x:A. F x                      Gamma |- T : U1
t     = (lambda x:A. f x) a              Gamma |- t : F a
e     = (lambda Z:U0. Z) (F a)           Gamma |- e : U0
                                         Gamma |- t : e
```

The last judgment must use the actual `ConversionRule`, with equality
`Symmetry (Reduce (Contract U0 (var fzero) (F a)))`. Thus the source and
target classifier are literally `F a` and `e`; their equality is checked,
not a renamed index. The head step of `t` yields `f a`, still at classifier
`F a`. This combines product formation, a genuinely dependent application,
an annotated abstraction, and inverse-beta classifier conversion. The
product is a term here: `ResourceTyping.infer selected T d = None` for every
`d`. Consequently an invariant promising resource acceptance of every
original typed subject already fails this test definitionally.

The named spine is a regression instance, **not coverage**. The substantive
pilot must supply the three following methods at arbitrary open indices.
Here `Obs_X(Gamma,rho,t,A)` denotes the candidate's still-to-be-defined
observation interface; it is not a new assumed law:

| Source constructor | Required method |
| --- | --- |
| `ProductRule A B a b p q` | Consume the child observations for `A:U_a` and `B:U_b` in the actual extended context, and construct the observation of `Pi A B : U_(max(a+1)b)`. This is a type-formation observation, not an `infer` witness for the product subject. |
| `ApplicationRule f u A B p q` | Consume the function observation at `Pi A B` and the argument observation at `A`; construct the observation of `app f u` at **`subst B u`**. The same argument/environment extension must feed the term and classifier substitutions. |
| `ConversionRule t A B r p q e` | Consume the observation at `A`, the independent observation of `B:U_r`, and evidence derived from the actual checked equality `e:A =beta B`; construct the observation at `B`. Equality transport cannot be a supplied semantic law. |

Start the conversion method with arbitrary open `Contract` fields, then
symmetry/transitivity and `PiRight`/`LamLeft` congruence, so binder dependence
and changes inside annotations are exercised. Remaining equality congruences
and all six typing methods are later obligations. Reuse the already accepted
`InvariantObstructions.detour_equality_accepted` and
`detour_typing_accepted` as tests of the intended full six-rule source: do not
silently require typing or strong normalization of equality intermediates.
The present pilot's restricted conversion cases must be labelled as such.

## What the observation has to contain

Before coding a method, write its concrete native type and the definition of
`Obs_X`. Keep the original context, subject, classifier, valuation/substitution
and any supplied operational endpoints as explicit indices. State which
independent context evidence validates `rho`, how lookup uses the original
declaration, and how extension interprets `B` at the **same** argument used
by application. Code/scope evidence alone does not connect those classifiers.
Do not use original typing itself as the semantic definition and then assume
the terminal consumer that is still to be constructed.

For a negative implementation, open a result `X:U0` first. A low payload can
be `X`, or another explicitly typed U0 fibre at fixed indices. It cannot
silently contain a resource certificate, its acceptance assertion, an
environment function, `Bottom:U1`, or a continuation type. In particular,
`Pi z:C. X` for the current `C:U3` is U4, and `E -> X` has rank `rank(E)+1`.
These binders may sit outside the low result fibre if the actual source
eliminator permits their ranks. Merely naming the whole continuation `P`
does not make it an admissible payload for the existing `Good_P`.

The needed terminal connection must also be written before expanding the
pilot: at `epsilon |- t:Bottom`, its specialized observation must either
construct appropriate probe resource evidence or consume a sufficient
indexed history to deliver the opened `X`. The history must itself come from
admitted source data or a proved negative construction; a successful history
is not an extra admission condition. An arbitrary classifier-free low
observation, or an arbitrary family supplied with the desired terminal
consumer, does not meet this contract. A separate executable extractor is
unnecessary when every consumer uses the same displayed endpoint indices.

## Existing results to reuse and the stopping rule

- [ResourceHeadTermination.v](../../../../theories/self_consistency/ResourceHeadTermination.v):
  `accepted_whnf` and `accepted_probe_refutes_bottom`; do not add another
  supplied-schedule termination lemma.
- [ApplicationInvariantPilot.v](../../../../theories/self_consistency/ApplicationInvariantPilot.v):
  `substitution_head_changes`, `normal_children_not_normalizing_application`,
  and `product_clause_not_same_fiber`. Normal children, raw head tags and a
  same-rank literal reducibility arrow are already excluded substitutes.
- [ConversionInvariantPilot.v](../../../../theories/self_consistency/ConversionInvariantPilot.v):
  `normal_output_agreement_not_transitive` and
  `equality_code_normal_reduct_transport`. The latter transports an existing
  normal reduct externally; it neither produces one nor internalizes strip.
- [ResourceConditionalObservations.v](../../../../theories/self_consistency/ResourceConditionalObservations.v):
  `guard_typed`, `conditional_typed`, `conjunction_typed` already implement
  the Good plumbing. Reuse them only after specifying a suitable low payload.
- [LookupHistory.v](../../../../theories/self_consistency/LookupHistory.v):
  `soundness_typed` is the existing indexed-history consumer, not a theorem
  that every admitted original proof generates a sufficient history.

**Pass:** a concrete interface with exact ranks, actual original-PTS terms
for the open product/application/conversion methods, and the displayed
dependent-spine instance, using only independently derived side conditions
and legitimate recursive observations. List any still-unproved terminal or
full-source clauses explicitly. Three local methods alone do not prove goal 5.

**Stop and revise:** the method needs its own desired output as a premise;
requires universal product resource acceptance; loses `subst B u`, context
lookup or annotations; assumes an equality intermediate normalizes; or its
literal motive exceeds the chosen source eliminator. Record the precise
failed type/equation. Do not respond by implementing more raw graph
constructors or assuming stronger graph witnesses.

Next exact read:
`cat docs/direct-r-handoff/verification/combinatory-goal5-roadmap-2026-11-07/NEXT-COVERAGE-PILOT.md`.
Next work is a scratch `ResourceTypeSensitiveCoveragePilot.v` with the
**concrete observation definition and open dependent-application method
signature first**, checked against the product and conversion requirements
above before implementing handlers. No live proof/config change or compiler
run is part of this design memo. If no such definition is available, that
missing semantic design is the blocker; the named regression is not a
replacement for it.
