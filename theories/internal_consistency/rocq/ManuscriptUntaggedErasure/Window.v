(** One input raw table, one independent zero-tag table, and two receiving tables.
    Register bounds depend on the two input widths. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import RawViews Workspace.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptSourceCoherence Require Untagged.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticCallEnvelope ArithmeticModelCarrier
 ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition base W V:=Add W(Add V(Exp(Storage.exponent W))).
Definition middle W V:=Workspace.price(base W V).
Definition width W V:=Workspace.price(middle W V).
Lemma base_sub W V f:st f(base W V)=base(st f W)(st f V).
Proof. unfold base,Storage.exponent;cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma width_sub W V f:st f(width W V)=width(st f W)(st f V).
Proof. unfold width,middle,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_subst,base_sub;reflexivity. Qed.
(** e0 bounds induction locals; e1/e2 raw source; e3/e4 untagged;
    e5/e6 raw receiver; e7/e8 six-rule receiver. *)
Definition models (e:env):=And(old(e 1)(e 2))(And(Untagged.table(e 3)(e 4))
 (And(old(e 5)(e 6))(And(TypingProgram.model(e 7)(e 6)(Succ(e 5))(e 8))
 (And(Le(e 1)(e 0))(And(Le(e 3)(e 0))(And(Le(width(e 1)(e 3))(e 5))(Le(width(e 1)(e 3))(e 7)))))))).
Lemma models_sub e f:subst_formula f(models e)=models(fun j=>st f(e j)).
Proof. unfold models,old,TypingProgram.model;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,
 Untagged.model_sub,ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,!width_sub;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,models_sub;unfold models,act;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Ltac take H:=first[exact H|exact(and_left _ _ _ H)|let h:=constr:(and_right _ _ _ H)in take h].
Definition raw_bound G W V:derives G(Le W(base W V)):=ArithmeticAdditionCancellation.extend_right _ _ _.
Lemma tags_bound G W V:derives G(Le V(base W V)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma paid_bound G W V x u (key:derives G(Le x W))(p:derives G(Storage.paid x u)):derives G(Le u(base W V)).
Proof. eapply transitive;[|eapply transitive with(t:=Add V(Exp(Storage.exponent W)));apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(Storage.grow _ _ _ _ key p)]. Qed.
Definition code (e:env)n v w:=fact(e 8)(Succ(e 7)) Code[n;v;w].
Definition ready (e:env)n x v w:=And(code e n v w)(And(sc(e 5)(e 6)n w)(Storage.paid x w)).
Definition result (e:env)n x v:=BEx(e 7)(ready(act S e)(shift_term n)(shift_term x)(shift_term v)(Var 0)).
Lemma ready_sub e n x v w f:subst_formula f(ready e n x v w)=ready(fun i=>st f(e i))(st f n)(st f x)(st f v)(st f w).
Proof. unfold ready,code,sc,Storage.paid,Storage.exponent;cbn [subst_formula];rewrite !fact_subst,ArithmeticNaturalTotality.envelope_subst;
 cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma ready_ren e n x v w f:rename_formula f(ready e n x v w)=ready(act f e)(rn f n)(rn f x)(rn f v)(rn f w).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,ready_sub;unfold ready,code,sc,act;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma result_sub e n x v f:subst_formula f(result e n x v)=result(fun i=>st f(e i))(st f n)(st f x)(st f v).
Proof. unfold result,BEx;cbn [subst_formula];rewrite ready_sub;cbn [subst_term];unfold ready,code,sc,act;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma result_ren e n x v f:rename_formula f(result e n x v)=result(act f e)(rn f n)(rn f x)(rn f v).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,result_sub;unfold result,ready,code,sc,act;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma small e n x v:bounded(result e n x v).
Proof. apply bounded_ex,bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|constructor]]. Qed.
Lemma store G e n x v w (r:derives G(ready e n x v w)):derives G(result e n x v).
Proof. apply(ex_intro _ _ w);unfold inst;cbn [subst_formula];rewrite ready_sub,!instantiate_shift_term;apply and_intro;
 [exact(Payment.within _ _ _ _ _ 2 (and_left _ _ _ r))|unfold ready,code,sc,act;rewrite !instantiate_shift_term;exact r]. Qed.
Definition open_result G e n x v Z (r:derives G(result e n x v))
 (go:forall J f,mv G J f->forall w,derives J(ready(act f e)(rn f n)(rn f x)(rn f v)w)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact r|];apply(go _ S (ArithmeticSourceModelWitnesses.under_binder G _) (Var 0));eapply and_right;apply here. Qed.
Lemma change G e n x v x' v' (X:derives G(Eq x x'))(V:derives G(Eq v v'))(D:derives G(result e n x v)):derives G(result e n x' v').
Proof. pose proof(eq_subst G x x' (result(act S e)(shift_term n)(Var 0)(shift_term v)))as a;
 pose proof(eq_subst G v v' (result(act S e)(shift_term n)(shift_term x')(Var 0)))as b.
 unfold inst in a,b;rewrite !result_sub,!instantiate_shift_term in a,b;unfold result,ready,code,sc,act in a,b;rewrite !instantiate_shift_term in a,b;exact(b V(a X D)). Qed.
