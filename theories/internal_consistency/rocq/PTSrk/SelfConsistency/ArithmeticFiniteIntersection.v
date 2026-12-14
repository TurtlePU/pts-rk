(** Finite intersections are constructed by bounded Separation. C specifies
    the candidate tables; no candidate relation is assumed to exist. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax
  ArithmeticEarlierValidity ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticFiniteComprehension
  ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticBoundedDigits.
Module ArithmeticFiniteIntersection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition meet C n := BAll (shift_term (capacity n)) (Imp (insert C) (member (Var 0) (Var 1))).
Lemma meet_bounded C n : bounded C->bounded (meet C n).
Proof. intro H;unfold meet;apply bounded_all,bounded_imp;
  [apply rename_bounded,H|apply ArithmeticBoundedDigits.digit_bounded]. Qed.
Lemma meet_rename C n f : rename_formula (lift_rename f) (meet C n)=
  meet (rename_formula (lift_rename f) C) (rename_term f n).
Proof.
  unfold meet,BAll;cbn [rename_formula rename_term lift_rename].
  rewrite ArithmeticEarlierValidity.insert_rename,member_rename,!rename_shift;reflexivity.
Qed.
Lemma meet_inst C n i : inst i (meet C n)=
  BAll (capacity n) (Imp C (member (Var 0) (shift_term i))).
Proof.
  unfold inst,meet,BAll;cbn [subst_formula subst_term lift_subst replace_zero].
  rewrite inst_insert_term,member_subst,!lift_shift,!instantiate_shift_term.
  cbn [subst_term lift_subst replace_zero];reflexivity.
Qed.
Definition construct G C n (HC:bounded C) : derives G
  (BEx (capacity n) (realizes (meet (insert C) (shift_term n)) (Var 0) (shift_term n))).
Proof. unfold insert,shift_term;rewrite <-(meet_rename C n S);apply separation,meet_bounded,HC. Defined.
Definition eliminate G C n i T (H:derives G (inst i (meet C n)))
  (HT:derives G (Le T (capacity n))) (HC:derives G (inst T C)) : derives G (member T i).
Proof.
  rewrite meet_inst in H;pose proof (all_elim G _ T H) as D.
  cbn [inst BAll subst_formula subst_term replace_zero] in D;rewrite member_subst,!instantiate_shift_term in D.
  cbn [subst_term replace_zero] in D;rewrite ?instantiate_shift_term in D.
  exact (imp_elim _ _ _ (imp_elim _ _ _ D HT) HC).
Defined.
Definition below G C n L T i
  (HL:derives G (realizes (meet C n) L n)) (HI:derives G (Le (Succ i) n))
  (HT:derives G (Le T (capacity n))) (HC:derives G (inst T C))
  (HM:derives G (member L i)) : derives G (member T i).
Proof. eapply eliminate;[eapply forward;[eapply use_member;eassumption|exact HM]|exact HT|exact HC]. Defined.
Definition above G C n L i
  (HL:derives G (realizes (meet C n) L n)) (HI:derives G (Le (Succ i) n))
  (HM:derives G (BAll (capacity n) (Imp C (member (Var 0) (shift_term i))))) :
  derives G (member L i).
Proof. eapply backward;[eapply use_member;eassumption|rewrite meet_inst;exact HM]. Defined.
End ArithmeticFiniteIntersection.
Print Assumptions ArithmeticFiniteIntersection.construct.
Print Assumptions ArithmeticFiniteIntersection.below.
Print Assumptions ArithmeticFiniteIntersection.above.
