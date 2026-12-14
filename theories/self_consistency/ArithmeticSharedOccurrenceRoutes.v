(** One funded occurrence graph handles an independently allocated first
    copy and every copy in a fixed lifted pass. Both inclusions follow from
    the ranks of the observers; no coherence between their tables is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteSupply ArithmeticRankedOccurrenceInduction ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSharedOccurrenceRoutes.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation inc:=ArithmeticOccurrenceCopyCarrier.includes.
Local Abbreviation copybox:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation layout:=ArithmeticOccurrenceRouteSupply.layout.
Local Abbreviation scalar:=ArithmeticOccurrenceRouteSupply.size.
Definition available (p t q:fs) z S H U P:=And (funds q z H)(And (Le S z)(And (inc p (copybox q))(And (inc t (copybox q))(And (Eq (q 7) U)(Eq (q 6) P))))).
Theorem allocate G p t S H U P X (A:derives G (models p))(B:derives G (models t))
 (go:forall K f q z,ext G K f->derives K (available (rs f p)(rs f t) q z (rn f S)(rn f H)(rn f U)(rn f P))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticOccurrenceCopyCarrier.widen G p t X A B);intros J g R C m;cbv zeta;intros I T.
 set (W:=rn g(Add(p 0)(t 0)));set (V:=rn g(Add(p 2)(t 2))).
 eapply (ArithmeticOccurrenceRouteSupply.allocate J (rn g S)(rn g H) W R V C (rn g U)(rn g P));intros K h Z b;cbv zeta;intros tab res S0 W0 V0 U0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (q:=layout (rn h(rn g S))(rn h(rn g H))(rn h W)(rn h R)(rn h V)(rn h C)(rn h(rn g U))(rn h(rn g P)) Z);pose (z:=scalar (rn h(rn g S))(rn h W)(rn h V)(rn h(rn g U))).
 eapply (go K _ q z (ArithmeticRankedOccurrenceInduction.compose G J K g h m b)).
 unfold available;rewrite <-!(rename_term_comp _ h g).
 apply and_intro;[apply and_intro;[exact tab|apply and_intro;[exact res|apply and_intro;[exact W0|apply and_intro;[exact V0|exact U0]]]]|apply and_intro;[exact S0|apply and_intro;[|apply and_intro;[|apply and_intro;apply eq_reflexivity]]]].
 - pose proof (b _ I) as e;rewrite ArithmeticOccurrenceCopyCarrier.includes_ren in e;unfold inc,models,rs in e|-*;cbn beta in e|-*;rewrite !rename_term_comp in e;exact e.
 - pose proof (b _ T) as e;rewrite ArithmeticOccurrenceCopyCarrier.includes_ren in e;unfold inc,models,rs in e|-*;cbn beta in e|-*;rewrite !rename_term_comp in e;exact e.
Qed.
End ArithmeticSharedOccurrenceRoutes.
Print Assumptions ArithmeticSharedOccurrenceRoutes.allocate.
