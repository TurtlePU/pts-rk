(** A raw Shift produces the two zero-rank translations and a Shift
    between those exact outputs. The two witnesses share one price. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptSourceCoherence Require Import UntaggedRows ShiftView.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sh:=shift_term. Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Definition both_rows e k x y u v:=And(ready(e 0)(e 2)x u)(And(ready(e 0)(e 2)y v)(graph(e 3)(e 4)k u v)).
Definition second e k x y u:=BEx(width(e 0))(both_rows(act S e)(sh k)(sh x)(sh y)(sh u)(Var 0)).
Definition packet e k x y:=BEx(width(e 0))(second(act S e)(sh k)(sh x)(sh y)(Var 0)).
Lemma both_sub e k x y u v s:subst_formula s(both_rows e k x y u v)=
 both_rows(fun i=>st s(e i))(st s k)(st s x)(st s y)(st s u)(st s v).
Proof. unfold both_rows,graph;cbn [subst_formula];rewrite !ready_sub,fact_subst;reflexivity. Qed.
Lemma second_sub e k x y u s:subst_formula s(second e k x y u)=
 second(fun i=>st s(e i))(st s k)(st s x)(st s y)(st s u).
Proof. unfold second,BEx;cbn [subst_formula];rewrite both_sub;unfold both_rows,act;
 rewrite !ArithmeticDigitSubstitution.lift_shift,width_sub;reflexivity. Qed.
Lemma packet_sub e k x y s:subst_formula s(packet e k x y)=packet(fun i=>st s(e i))(st s k)(st s x)(st s y).
Proof. unfold packet,BEx;cbn [subst_formula];rewrite second_sub;unfold second,both_rows,act;
 rewrite !ArithmeticDigitSubstitution.lift_shift,width_sub;reflexivity. Qed.
Lemma packet_ren e k x y f:rename_formula f(packet e k x y)=packet(act f e)(rn f k)(rn f x)(rn f y).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,packet_sub;unfold packet,second,both_rows,act;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma put G e k x y u v (L:derives G(ready(e 0)(e 2)x u))(R:derives G(ready(e 0)(e 2)y v))
 (D:derives G(graph(e 3)(e 4)k u v)):derives G(packet e k x y).
Proof.
 apply(ex_intro _ _ u);unfold inst;cbn [subst_formula];rewrite second_sub;
 unfold act;rewrite !instantiate_shift_term;apply and_intro;[exact(Payment.within _ _ _ _ _ 1(and_left _ _ _ L))|].
 apply(ex_intro _ _ v);unfold inst;cbn [subst_formula];rewrite both_sub;unfold both_rows,act;
 rewrite !instantiate_shift_term;apply and_intro;[exact(Payment.within _ _ _ _ _ 1(and_left _ _ _ R))|].
 apply and_intro;[exact L|apply and_intro;assumption].
Qed.
Lemma take G e k x y Z (h:derives G(packet e k x y))
 (use:forall J f u v,mv G J f->derives J(ready(rn f(e 0))(rn f(e 2))(rn f x)u)->
 derives J(ready(rn f(e 0))(rn f(e 2))(rn f y)v)->derives J(graph(rn f(e 3))(rn f(e 4))(rn f k)u v)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact h|]. eapply ex_elim;[eapply and_right;apply here|].
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match goal with |-derives (?A::?J) _=>pose proof(and_right _ _ _ (here J A))as data end.
 match type of data with derives ?J _=>assert(D:derives J(both_rows(act(fun i=>S(S i))e)
   (rn(fun i=>S(S i))k)(rn(fun i=>S(S i))x)(rn(fun i=>S(S i))y)(Var 1)(Var 0))) end.
 { unfold both_rows,act;repeat rewrite <-(rename_term_comp _ S S);exact data. }
 apply(use _ (fun i=>S(S i))(Var 1)(Var 0)).
 - intros F d;unfold shift_formula in *;rewrite <-ArithmeticDomainSyntax.rename_formula_comp.
   apply ArithmeticSourceModelWitnesses.under_binder,ArithmeticSourceModelWitnesses.under_binder,d.
 - exact(and_left _ _ _ D).
 - exact(and_left _ _ _ (and_right _ _ _ D)).
 - exact(and_right _ _ _ (and_right _ _ _ D)).
Qed.
Lemma small e k x y:bounded(packet e k x y).
Proof.
 assert(R:forall W H t u,bounded(ready W H t u)).
 { intros;apply bounded_and;[apply fact_bounded|apply bounded_le]. }
 unfold packet,second,both_rows;apply bounded_ex,bounded_ex,bounded_and;[apply R|].
 apply bounded_and;[apply R|apply fact_bounded].
Qed.
Print Assumptions put.
Print Assumptions take.
