(** Semiring equalities as actual EA deductions, used by the literal table
    constructors. No native arithmetic equality is an object-language rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity.
Module ArithmeticMultiplicationLaws.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition permute G s t u : derives G (Eq (Add (Add s t) u) (Add (Add s u) t)).
Proof.
  eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
  eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticAdditionOrder.commutative|].
  apply symmetry,ArithmeticAdditionAssociativity.associative.
Defined.
Definition zero_left_all : derives [] (All (Eq (Mul Zero (Var 0)) Zero)).
Proof.
  apply induct;[constructor|apply arithmetic,multiplication_zero|].
  apply all_intro,imp_intro.
  eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
  eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_zero|apply here].
Defined.
Definition zero_left G t : derives G (Eq (Mul Zero t) Zero).
Proof. exact (all_elim G _ t (closed G _ zero_left_all)). Defined.
Definition one_right G t : derives G (Eq (Mul t (Succ Zero)) t).
Proof.
  eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
  eapply ArithmeticEquality.transitivity;[apply addition_left;apply arithmetic,multiplication_zero|].
  apply ArithmeticAdditionOrder.left_zero.
Defined.
Definition successor_left_all s : derives [] (All (Eq (Mul (Succ (shift_term s)) (Var 0))
  (Add (Mul (shift_term s) (Var 0)) (Var 0)))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_zero|].
    apply symmetry;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_zero|apply arithmetic,multiplication_zero].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
    eapply ArithmeticEquality.transitivity;[apply addition_left,here|].
    eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply successor,permute|].
    apply symmetry;eapply ArithmeticEquality.transitivity;[apply addition_left;apply arithmetic,multiplication_successor|].
    apply arithmetic,addition_successor.
Defined.
Definition successor_left G s t : derives G (Eq (Mul (Succ s) t) (Add (Mul s t) t)).
Proof.
  pose proof (all_elim G _ t (closed G _ (successor_left_all s))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact D.
Defined.
Definition commutative_all s : derives [] (All (Eq (Mul (shift_term s) (Var 0)) (Mul (Var 0) (shift_term s)))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_zero|apply symmetry,zero_left].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
    eapply ArithmeticEquality.transitivity;[apply addition_left,here|apply symmetry,successor_left].
Defined.
Definition commutative G s t : derives G (Eq (Mul s t) (Mul t s)).
Proof.
  pose proof (all_elim G _ t (closed G _ (commutative_all s))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact D.
Defined.
Definition distribute_right_all s t : derives [] (All (Eq
  (Mul (shift_term s) (Add (shift_term t) (Var 0)))
  (Add (Mul (shift_term s) (shift_term t)) (Mul (shift_term s) (Var 0))))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply multiplication_right;apply arithmetic,addition_zero|].
    apply symmetry;eapply ArithmeticEquality.transitivity;[apply addition_right;apply arithmetic,multiplication_zero|].
    apply arithmetic,addition_zero.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply multiplication_right;apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
    eapply ArithmeticEquality.transitivity;[apply addition_left,here|].
    eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
    apply symmetry,addition_right;apply arithmetic,multiplication_successor.
Defined.
Definition distribute_right G s t u : derives G (Eq (Mul s (Add t u)) (Add (Mul s t) (Mul s u))).
Proof.
  pose proof (all_elim G _ u (closed G _ (distribute_right_all s t))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact D.
Defined.
Definition distribute_left G s t u : derives G (Eq (Mul (Add s t) u) (Add (Mul s u) (Mul t u))).
Proof.
  eapply ArithmeticEquality.transitivity;[apply commutative|].
  eapply ArithmeticEquality.transitivity;[apply distribute_right|].
  apply addition;apply commutative.
Defined.
Definition associative_all s t : derives [] (All (Eq
  (Mul (Mul (shift_term s) (shift_term t)) (Var 0))
  (Mul (shift_term s) (Mul (shift_term t) (Var 0))))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_zero|].
    apply symmetry;eapply ArithmeticEquality.transitivity;[apply multiplication_right;apply arithmetic,multiplication_zero|].
    apply arithmetic,multiplication_zero.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|].
    eapply ArithmeticEquality.transitivity;[apply addition_left,here|].
    apply symmetry;eapply ArithmeticEquality.transitivity;[apply multiplication_right;apply arithmetic,multiplication_successor|].
    apply distribute_right.
Defined.
Definition associative G s t u : derives G (Eq (Mul (Mul s t) u) (Mul s (Mul t u))).
Proof.
  pose proof (all_elim G _ u (closed G _ (associative_all s t))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact D.
Defined.
End ArithmeticMultiplicationLaws.
Print Assumptions ArithmeticMultiplicationLaws.commutative.
Print Assumptions ArithmeticMultiplicationLaws.distribute_right.
Print Assumptions ArithmeticMultiplicationLaws.associative.
