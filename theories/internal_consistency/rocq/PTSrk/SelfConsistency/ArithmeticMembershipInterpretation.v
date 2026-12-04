(** Interpreting references by the original membership predicate gives the
    literal table formula. This is a syntax identity, not a truth axiom. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits
  ArithmeticPositiveSyntax ArithmeticPositiveInterpretation.
Module ArithmeticMembershipInterpretation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation.
Definition membership T:=member (shift_term T) (Var 0).
Lemma membership_bounded T : bounded (membership T).
Proof. apply ArithmeticBoundedDigits.digit_bounded. Qed.
Lemma membership_inst T t : inst t (membership T)=member T t.
Proof. unfold inst,membership;rewrite member_subst;cbn [subst_term replace_zero];rewrite instantiate_shift_term;reflexivity. Qed.
Lemma membership_insert T : ArithmeticInductionSyntax.insert (membership T)=membership (shift_term T).
Proof. unfold ArithmeticInductionSyntax.insert,membership;rewrite member_rename,rename_shift;reflexivity. Qed.
Lemma interpret_membership p : forall T n,interpret p (membership T) n=formula_of p T n.
Proof. induction p;intros;cbn [interpret formula_of];rewrite ?membership_inst,?IHp1,?IHp2;
  try reflexivity;rewrite membership_insert,IHp;reflexivity. Qed.
End ArithmeticMembershipInterpretation.
Print Assumptions ArithmeticMembershipInterpretation.interpret_membership.
