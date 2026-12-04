(** Successor laws used by the bounded halving construction. All equalities
    and inequalities are deductions in the independent EA calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions.
Module ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition left_successor_all s : derives [] (All
  (Eq (Add (Succ (shift_term s)) (Var 0)) (Succ (Add (shift_term s) (Var 0))))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_zero|].
    apply symmetry,successor;apply arithmetic,addition_zero.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply successor,here|].
    apply symmetry,successor;apply arithmetic,addition_successor.
Defined.
Definition left_successor G s t : derives G (Eq (Add (Succ s) t) (Succ (Add s t))).
Proof.
  pose proof (all_elim G _ t (closed G _ (left_successor_all s))) as H.
  cbn [inst subst_formula subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact H.
Defined.
Definition double_successor G t : derives G (Eq (Add (Succ t) (Succ t)) (Succ (Succ (Add t t)))).
Proof. eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor,left_successor]. Defined.

Definition successor_monotone_all s : derives [] (All
  (Imp (Le (shift_term s) (Var 0)) (Le (Succ (shift_term s)) (Succ (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro.
    eapply left_equality;[apply symmetry,successor;eapply forward;[apply arithmetic,order_zero|apply here]|apply reflexive].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply or_elim.
    + eapply forward;[apply arithmetic,order_successor|apply here].
    + apply successor_right;eapply imp_elim;[apply under,under,here|apply here].
    + eapply left_equality;[apply symmetry,successor;apply here|apply reflexive].
Defined.
Definition successor_monotone G s t (H:derives G (Le s t)) : derives G (Le (Succ s) (Succ t)).
Proof.
  pose proof (all_elim G _ t (closed G _ (successor_monotone_all s))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
End ArithmeticSuccessorDeductions.
Print Assumptions ArithmeticSuccessorDeductions.left_successor.
Print Assumptions ArithmeticSuccessorDeductions.double_successor.
Print Assumptions ArithmeticSuccessorDeductions.successor_monotone.
