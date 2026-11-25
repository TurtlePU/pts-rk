(** Any observed lifted pass on a zero-cap source is the actual diagonal
    pass, even if the two observations use different carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticZeroCapStationary ArithmeticStationaryPassNodes ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassComparisonSyntax ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassFunctionality ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCallSyntax.
Module ArithmeticZeroCapPassIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation cap:=ArithmeticStationaryPassNodes.cap.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation equal:=ArithmeticLiftedPassComparisonSyntax.equal.
Definition pair (q t:fs)(i:nat):=match i with 0=>q 0|1=>q 1|2=>q 2|3=>q 3|4=>q 4|5=>q 5|S(S(S(S(S(S j)))))=>t j end.
Definition rank (p q:fs)(i:nat):=match i with 0=>p 0|1=>p 1|2=>p 2|3=>p 3|S(S(S(S j)))=>q j end.
Definition fresh (q:fs) W T (i:nat):=match i with 0=>W|1=>T|_=>q i end.
Lemma cap_ren x f:rn f (cap x)=cap(rn f x).
Proof. unfold cap,ArithmeticLiftedPassProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition choose G p q Z (go:forall K f T,ext G K f->derives K (tables(fresh(ren f q)(cap(rn f(p 0))) T))->derives K (rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact (ArithmeticLiftedPassProgram.exists_model G (cap(p 0))(q 2)(Succ(q 3))(q 4)(Succ(q 5)))|].
 eapply (go _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G _)).
 match goal with |-derives ?C _=>change (derives C (ArithmeticLiftedPassProgram.model (cap(rn S (p 0)))(rn S (q 2))(Succ(rn S(q 3)))(rn S(q 4))(Succ(rn S(q 5)))(Var 0))) end;rewrite <-cap_ren;eapply and_right;apply here.
Defined.
Theorem fixed G p q n t l g h u a (M:derives G (model_at p))(P:derives G (valid q))(R:derives G (entry p Zero n t l g h))(O:derives G (seen q n t l u a)):derives G (equal u a t l).
Proof.
 eapply (choose G p q);intros K f T mv Q;pose(y:=fresh(ren f q)(cap(rn f(p 0))) T).
 assert (L:derives K (valid(ren f q))) by (rewrite <-ArithmeticLiftedPassAgreementEffects.valid_ren;exact (mv _ P)).
 pose proof (mv _ R) as r0;unfold entry in r0;rewrite ArithmeticRankedRedexProgram.fact_rename in r0.
 pose proof (mv _ O) as o;rewrite ArithmeticLiftedPassFunctionality.seen_ren in o.
 pose proof (mv _ M) as mm;unfold model_at in mm;rewrite ArithmeticRankedRedexProgram.model_rename in mm.
 unfold equal;cbn [rename_formula].
 eapply (ArithmeticLiftedPassFunctionality.agree K (pair(ren f q)y)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f t)(rn f l));[apply and_intro;[exact L|apply and_intro;[exact Q|eapply and_right;exact L]]|exact o|].
 eapply (ArithmeticZeroCapStationary.diagonal K (rank(ren f p)y)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h));[exact mm|exact Q|apply reflexive|exact r0].
Qed.
End ArithmeticZeroCapPassIdentity.
Print Assumptions ArithmeticZeroCapPassIdentity.fixed.
