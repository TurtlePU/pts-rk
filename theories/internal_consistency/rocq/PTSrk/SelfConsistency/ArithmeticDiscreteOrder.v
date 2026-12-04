(** Discrete linear order proved inside the original EA calculus. These
    deductions support quotient comparisons without appealing to native lia
    as an object-language proof rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions.
Module ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition reflects_all s : derives [] (All
  (Imp (Le (Succ (shift_term s)) (Succ (Var 0))) (Le (shift_term s) (Var 0)))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro.
    eapply or_elim;[eapply forward;[apply arithmetic,order_successor|apply here]| |].
    + apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|].
      eapply forward;[apply arithmetic,order_zero|apply here].
    + eapply right_equality;[eapply imp_elim;[apply arithmetic,successor_injective|apply here]|apply reflexive].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply or_elim;[eapply forward;[apply arithmetic,order_successor|apply here]| |].
    + apply successor_right;eapply imp_elim;[apply under,under,here|apply here].
    + eapply right_equality;[eapply imp_elim;[apply arithmetic,successor_injective|apply here]|apply reflexive].
Defined.
Definition reflects G s t (H:derives G (Le (Succ s) (Succ t))) : derives G (Le s t).
Proof.
  pose proof (all_elim G _ t (closed G _ (reflects_all s))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
Definition discrete_all s : derives [] (All (Imp (Le (shift_term s) (Var 0))
  (Or (Eq (shift_term s) (Var 0)) (Le (Succ (shift_term s)) (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro,or_left.
    eapply forward;[apply arithmetic,order_zero|apply here].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply or_elim;[eapply forward;[apply arithmetic,order_successor|apply here]| |].
    + eapply or_elim;[eapply imp_elim;[apply under,under,here|apply here]| |].
      * apply or_right;eapply right_equality;[apply successor;apply here|apply reflexive].
      * apply or_right,successor_right,here.
    + apply or_left,here.
Defined.
Definition discrete G s t (H:derives G (Le s t)) : derives G (Or (Eq s t) (Le (Succ s) t)).
Proof.
  pose proof (all_elim G _ t (closed G _ (discrete_all s))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
Definition compare_all s : derives [] (All
  (Or (Le (shift_term s) (Var 0)) (Le (Succ (Var 0)) (shift_term s)))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply or_elim;[apply discrete,zero| |].
    + apply or_left;eapply left_equality;[apply here|apply reflexive].
    + apply or_right,here.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply or_elim;[apply here| |].
    + apply or_left,successor_right,here.
    + eapply or_elim;[apply discrete,here| |].
      * apply or_left;eapply left_equality;[apply here|apply reflexive].
      * apply or_right,here.
Defined.
Definition compare G s t : derives G (Or (Le s t) (Le (Succ t) s)).
Proof.
  pose proof (all_elim G _ t (closed G _ (compare_all s))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K;exact K.
Defined.
Definition successor_impossible_all : derives [] (All (Not (Le (Succ (Var 0)) (Var 0)))).
Proof.
  apply induct;[repeat constructor| |].
  - apply imp_intro;eapply imp_elim;[apply arithmetic,successor_nonzero|].
    eapply forward;[apply arithmetic,order_zero|apply here].
  - apply all_intro,imp_intro,imp_intro.
    eapply imp_elim;[apply under,here|apply reflects,here].
Defined.
Definition successor_impossible G t : derives G (Not (Le (Succ t) t)).
Proof. exact (all_elim G _ t (closed G _ successor_impossible_all)). Defined.
End ArithmeticDiscreteOrder.
Print Assumptions ArithmeticDiscreteOrder.reflects.
Print Assumptions ArithmeticDiscreteOrder.discrete.
Print Assumptions ArithmeticDiscreteOrder.compare.
Print Assumptions ArithmeticDiscreteOrder.successor_impossible.
