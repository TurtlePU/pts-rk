(** Addition's commutativity and monotonicity as EA deduction data. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions.
Module ArithmeticAdditionOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition left_zero_all : derives [] (All (Eq (Add Zero (Var 0)) (Var 0))).
Proof.
  apply induct;[constructor|apply arithmetic,addition_zero|].
  apply all_intro,imp_intro;eapply ArithmeticEquality.transitivity;
    [apply arithmetic,addition_successor|apply successor,here].
Defined.
Definition left_zero G t : derives G (Eq (Add Zero t) t).
Proof. exact (all_elim G _ t (closed G _ left_zero_all)). Defined.
Definition commutative_all s : derives [] (All (Eq
  (Add (shift_term s) (Var 0)) (Add (Var 0) (shift_term s)))).
Proof.
  apply induct;[constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_zero|apply symmetry,left_zero].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply successor,here|apply symmetry,left_successor].
Defined.
Definition commutative G s t : derives G (Eq (Add s t) (Add t s)).
Proof.
  pose proof (all_elim G _ t (closed G _ (commutative_all s))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K;exact K.
Defined.
Definition monotone_all s t : derives [] (All (Imp (Le (shift_term s) (shift_term t))
  (Le (Add (shift_term s) (Var 0)) (Add (shift_term t) (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term;apply imp_intro.
    eapply left_equality;[apply symmetry;apply arithmetic,addition_zero|].
    eapply right_equality;[apply symmetry;apply arithmetic,addition_zero|apply here].
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite !next_shift.
    apply imp_intro;eapply left_equality;[apply symmetry;apply arithmetic,addition_successor|].
    eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|].
    apply successor_monotone;eapply imp_elim;[apply under,here|apply here].
Defined.
Definition left_monotone G s t u (H:derives G (Le s t)) : derives G (Le (Add s u) (Add t u)).
Proof.
  pose proof (all_elim G _ u (closed G _ (monotone_all s t))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K;rewrite !instantiate_shift_term in K.
  exact (imp_elim _ _ _ K H).
Defined.
Definition right_monotone G s t u (H:derives G (Le s t)) : derives G (Le (Add u s) (Add u t)).
Proof.
  eapply left_equality;[apply commutative|].
  eapply right_equality;[apply commutative|apply left_monotone;exact H].
Defined.
Definition monotone G s t u v (H:derives G (Le s t)) (K:derives G (Le u v)) :
  derives G (Le (Add s u) (Add t v)).
Proof. eapply ArithmeticOrderDeductions.transitive;[apply left_monotone;exact H|apply right_monotone;exact K]. Defined.
End ArithmeticAdditionOrder.
Print Assumptions ArithmeticAdditionOrder.commutative.
Print Assumptions ArithmeticAdditionOrder.monotone.
