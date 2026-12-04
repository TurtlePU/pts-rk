(** Bounded course-of-values induction derived from the original EA induction
    scheme. The invariant may carry arbitrary free arithmetic parameters. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticDomainDeductions ArithmeticInductionSyntax.
Module ArithmeticStrongInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Definition row_equality G A i j (E:derives G (Eq (Var i) (Var j)))
  (H:derives G (row A i)) : derives G (row A j).
Proof. pose proof (eq_subst G (Var i) (Var j) (insert A)) as K;
  rewrite !inst_insert in K;exact (K E H). Defined.
Definition past_zero G A : derives G (before A Zero).
Proof.
  apply all_intro,imp_intro,imp_intro,false_elim.
  eapply imp_elim;[apply arithmetic,successor_nonzero|].
  eapply forward;[apply arithmetic,order_zero|apply here].
Defined.
Definition past_successor G A (H:derives G (past A)) (K:derives G A) :
  derives G (before (insert A) (Succ (Var 0))).
Proof.
  pose proof (fresh_all G _ H) as HP.
  pose proof (renaming G _ S K) as HK.
  apply all_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HJ:derives C (Le (Var 0) (Var 1)))
    by (apply reflects,here) end.
  eapply or_elim;[apply discrete;exact HJ| |].
  - rewrite <-(row_zero (insert A));eapply row_equality.
    + apply symmetry,here.
    + rewrite row_insert_one;relax HK.
  - eapply imp_elim;[eapply imp_elim;[relax HP|apply under;exact HJ]|apply here].
Defined.
Definition course_of_values G A (HA:bounded A) (HP:derives G (progressive A)) :
  derives G (All A).
Proof.
  assert (Hpast:derives G (All (past A))).
  { apply induct;[apply past_bounded;exact HA|rewrite past_inst;apply past_zero|].
    apply all_intro,imp_intro;rewrite past_next.
    apply past_successor;[apply here|].
    eapply imp_elim;[apply under;exact (fresh_all G _ HP)|apply here]. }
  apply all_intro;eapply imp_elim;[exact (fresh_all G _ HP)|exact (fresh_all G _ Hpast)].
Defined.
Definition strong_induction A (HA:bounded A) : derives [] (Imp (progressive A) (All A)).
Proof. apply imp_intro;apply course_of_values;[exact HA|apply here]. Defined.
End ArithmeticStrongInduction.
Print Assumptions ArithmeticStrongInduction.course_of_values.
Print Assumptions ArithmeticStrongInduction.strong_induction.
