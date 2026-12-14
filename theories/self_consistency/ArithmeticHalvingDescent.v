(** Quotients by two strictly decrease positive values above one, inside EA. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
  ArithmeticPositiveCases ArithmeticBinaryValueLaws ArithmeticHalvingDeductions ArithmeticFormulaActions ArithmeticCallBounds.
Module ArithmeticHalvingDescent.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticBinaryValueLaws.ArithmeticBinaryValueLaws ArithmeticHalvingDeductions.ArithmeticHalvingDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallBounds.ArithmeticCallBounds.
Definition quotient_total G n : derives G (quotient n).
Proof.
  pose proof (all_elim G _ n (closed G _ total_all)) as H.
  cbn [inst quotient BEx half subst_formula subst_term replace_zero lift_subst] in H.
  exact H.
Defined.
Definition value_equal G odd a b (E:derives G (Eq a b)) : derives G (Eq (value odd a) (value odd b)).
Proof. destruct odd;cbn [value];[apply successor|];apply addition;exact E. Defined.
Definition zero_value G odd : derives G (Eq (value odd Zero) (if odd then Succ Zero else Zero)).
Proof. destruct odd;cbn [value];[apply successor|];apply arithmetic,addition_zero. Defined.
Definition child_positive G odd n q (HN:derives G (Le (Succ (Succ Zero)) n))
  (E:derives G (Eq n (value odd q))) : derives G (Le (Succ Zero) q).
Proof.
  eapply or_elim;[apply discrete,zero| |apply here].
  apply false_elim.
  match goal with |-derives ?C _ =>assert (HZ:derives C (Eq n (if odd then Succ Zero else Zero))) end.
  { eapply ArithmeticEquality.transitivity;[apply under;exact E|].
    eapply ArithmeticEquality.transitivity;[apply value_equal,symmetry,here|apply zero_value]. }
  match goal with |-derives ?C _ =>assert (HB:derives C (Le (Succ (Succ Zero)) (if odd then Succ Zero else Zero)))
    by (eapply right_equality;[exact HZ|apply under;exact HN]) end.
  destruct odd;eapply imp_elim;[apply successor_impossible|exact HB|apply successor_impossible|apply forget_successor;exact HB].
Defined.
Definition child_descent G odd n q (HN:derives G (Le (Succ (Succ Zero)) n))
  (E:derives G (Eq n (value odd q))) : derives G (Le (Succ q) n).
Proof. eapply right_equality;[apply symmetry;exact E|apply child_smaller;eapply child_positive;eassumption]. Defined.
End ArithmeticHalvingDescent.
Print Assumptions ArithmeticHalvingDescent.quotient_total.
Print Assumptions ArithmeticHalvingDescent.child_positive.
Print Assumptions ArithmeticHalvingDescent.child_descent.
