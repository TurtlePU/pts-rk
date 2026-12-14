(** The economic bound is on the proof actually written in the receiver. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticEquality ArithmeticCallArguments.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSignedSubstitution Require Answer.
From ManuscriptPricedLift Require Profile.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition packet e b n x y r h:=BEx(Profile.limit r h)
 (Answer.written(mapped shift_term e)b(shift_term n)(Var 0)(shift_term x)(shift_term y)).
Lemma ren e b n x y r h f:rename_formula f(packet e b n x y r h)=packet(act f e)b(rn f n)(rn f x)(rn f y)(rn f r)(rn f h).
Proof. unfold packet,BEx,Answer.written,mapped;cbn [rename_formula];rewrite fact_rename,!ArithmeticFormulaActions.rename_shift;cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma sub e b n x y r h f:subst_formula f(packet e b n x y r h)=packet(mapped(subst_term f)e)b(subst_term f n)(subst_term f x)(subst_term f y)(subst_term f r)(subst_term f h).
Proof. unfold packet,BEx,Answer.written,mapped;cbn [subst_formula];rewrite fact_subst,!ArithmeticDigitSubstitution.lift_shift;cbn [map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma put G e b n x y r h c (row:derives G(Answer.written e b n c x y))(price:derives G(Le c(Profile.limit r h))):derives G(packet e b n x y r h).
Proof. apply(ex_intro _ _ c);unfold inst,packet,BEx,Answer.written,mapped;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;exact(and_intro _ _ _ price row). Qed.
Lemma read G e b n x y r h Z (has:derives G(packet e b n x y r h))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall c,derives J(Le c(Profile.limit(rn f r)(rn f h)))->
  derives J(Answer.written(act f e)b(rn f n)c(rn f x)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact has|]. match goal with |-derives (?A :: ?I) _=>pose(row:=here I A)end.
 exact(go _ S(ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0)(and_left _ _ _ row)(and_right _ _ _ row)).
Qed.
Lemma endpoints G e b n x y x' y' r h (lx:derives G(Eq x x'))(ly:derives G(Eq y y'))(has:derives G(packet e b n x y r h)):
 derives G(packet e b n x' y' r h).
Proof. eapply read;[exact has|];intros J f m c price row;rewrite ren;eapply put;[|exact price].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(m _ lx)|exact(m _ ly)|exact row].
Qed.
