(** A least positive finite relation is a fixed point. The reverse direction
    derives rule inversion internally by separating the actual one-step image. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaSubstitution ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax
  ArithmeticFiniteLeastRelation.
Module ArithmeticFiniteFixedPoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveActions.ArithmeticPositiveActions ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation.
Definition image p L n:=formula_of p (shift_term L) (shift_term n).
Lemma image_rename p L n f : rename_formula (lift_rename f) (image p L n)=
  image (rename (lift_rename f) p) (rename_term f L) (rename_term f n).
Proof. unfold image;rewrite formula_rename,!rename_shift;reflexivity. Qed.
Lemma image_insert p L n : ArithmeticInductionSyntax.insert (image p L n)=
  image (insert p) (shift_term L) (shift_term n).
Proof. apply image_rename. Qed.
Lemma image_zero p L n : inst (Var 0) (image (insert p) (shift_term L) (shift_term n))=image p L n.
Proof. rewrite <-image_insert;apply instantiate_lift_shift. Qed.
Definition use_image G p L T n i (H:derives G (realizes (image p L n) T n))
  (HI:derives G (Le (Succ i) n)) : derives G (Iff (member T i) (inst i (image p L n))).
Proof. eapply use_member;[exact H|exact HI]. Defined.
Definition realizes_transfer G A X Y n (HR:derives G (realizes A X n))
  (HXY:derives G (included X Y n)) (HYX:derives G (included Y X n)) :
  derives G (realizes A Y n).
Proof.
  rename X into TX;rename Y into TY.
  pose proof (fresh_all G _ HR) as D.
  pose proof (renaming _ _ S HXY) as DXY;rewrite included_rename in DXY.
  pose proof (renaming _ _ S HYX) as DYX;rewrite included_rename in DYX.
  apply all_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>
    assert (E:derives C (Iff (member (shift_term TX) (Var 0)) A)) by
      (eapply imp_elim;[eapply imp_elim;[relax D|apply under,here]|apply here]) end.
  apply and_intro;apply imp_intro.
  - eapply forward;[apply under;exact E|].
    eapply use_included;[relax DYX|apply under,here|apply here].
  - eapply use_included;[relax DXY|apply under,here|].
    eapply backward;[apply under;exact E|apply here].
Defined.
Definition image_below G p L T n (HC:derives G (closed p L n))
  (HR:derives G (realizes (image p L n) T n)) : derives G (included T L n).
Proof.
  pose proof (renaming _ _ S HC) as HC0;rewrite closed_rename in HC0.
  pose proof (renaming _ _ S HR) as HR0;rewrite realizes_rename,image_rename in HR0.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>
    assert (HI:derives C (Le (Succ (Var 0)) (shift_term n))) by (apply under,here);
    pose proof (use_image C (insert p) (shift_term L) (shift_term T) (shift_term n) (Var 0)
      ltac:(relax HR0) HI) as D end.
  rewrite image_zero in D.
  unfold closed in HC;pose proof (fresh_all G _ HC) as K.
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax K|apply under,under,here]|exact HI]|].
  eapply forward;[exact D|apply here].
Defined.
Definition image_closed G p L T n (HC:derives G (closed p L n))
  (HR:derives G (realizes (image p L n) T n)) : derives G (closed p T n).
Proof.
  pose proof (image_below G p L T n HC HR) as Hsub.
  pose proof (renaming _ _ S Hsub) as Hsub0;rewrite included_rename in Hsub0.
  pose proof (renaming _ _ S HR) as HR0;rewrite realizes_rename,image_rename in HR0.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>
    pose proof (use_image C (insert p) (shift_term L) (shift_term T) (shift_term n) (Var 0)
      ltac:(relax HR0) ltac:(apply under,here)) as D end.
  rewrite image_zero in D;eapply backward;[exact D|].
  eapply monotone;[relax Hsub0|apply here].
Defined.
Definition reverse G p L n (HP:bounded_expression p) (HL:derives G (least p L n)) :
  derives G (realizes (image p L n) L n).
Proof.
  pose proof (least_closed G p L n HL) as HC.
  pose proof (renaming _ _ S HL) as HL0;rewrite least_rename in HL0.
  pose proof (renaming _ _ S HC) as HC0;rewrite closed_rename in HC0.
  pose proof (separation G (image p L n) n (formula_bounded p HP (shift_term L) (shift_term n))) as DS.
  unfold subset in DS;rewrite image_insert in DS.
  eapply ex_elim;[exact DS|].
  match goal with |-derives ?C _=>
    assert (HR:derives C (realizes (image (insert p) (shift_term L) (shift_term n)) (Var 0) (shift_term n)))
      by (eapply and_right;apply here);
    pose proof (image_closed C (insert p) (shift_term L) (Var 0) (shift_term n)
      ltac:(apply under;exact HC0) HR) as HT;
    pose proof (below_included C (insert p) (shift_term L) (Var 0) (shift_term n)
      ltac:(apply under;exact HL0) ltac:(eapply and_left;apply here) HT) as HS end.
  unfold shift_formula;rewrite realizes_rename,image_rename.
  eapply realizes_transfer;[exact HR| |exact HS].
  eapply image_below;[apply under;exact HC0|exact HR].
Defined.
End ArithmeticFiniteFixedPoint.
Print Assumptions ArithmeticFiniteFixedPoint.image_closed.
Print Assumptions ArithmeticFiniteFixedPoint.reverse.
