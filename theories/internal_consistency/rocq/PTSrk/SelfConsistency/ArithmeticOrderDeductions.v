(** Order laws derived in the original EA calculus. Numerical reasoning in
    the metatheory only checks variable indices; every arithmetic claim below
    is an actual first-order deduction from the ten schemes and bounded induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions.
Module ArithmeticOrderDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition induct G A (HA:bounded A) (H0:derives G (inst Zero A))
  (HS:derives G (All (Imp A (subst_formula next_subst A)))) : derives G (All A):=
  imp_elim _ _ _ (arithmetic G _ (bounded_induction A HA)) (and_intro _ _ _ H0 HS).
Definition closed G A (d:derives [] A) : derives G A.
Proof. refine (weaken [] G A _ d);intros B HB;inversion HB. Defined.
Definition right_equality G s t u (E:derives G (Eq t u)) (H:derives G (Le s t)) :
  derives G (Le s u).
Proof.
  pose proof (eq_subst G t u (Le (shift_term s) (Var 0))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K.
  rewrite !instantiate_shift_term in K;exact (K E H).
Defined.
Definition left_equality G s t u (E:derives G (Eq s t)) (H:derives G (Le s u)) :
  derives G (Le t u).
Proof.
  pose proof (eq_subst G s t (Le (Var 0) (shift_term u))) as K.
  cbn [inst subst_formula subst_term replace_zero] in K.
  rewrite !instantiate_shift_term in K;exact (K E H).
Defined.

Definition zero_all : derives [] (All (Le Zero (Var 0))).
Proof.
  apply induct;[constructor| |].
  - eapply backward;[apply arithmetic,order_zero|apply eq_reflexivity].
  - apply all_intro,imp_intro;cbn [subst_formula next_subst subst_term].
    eapply backward;[apply arithmetic,order_successor|apply or_left,here].
Defined.
Definition zero G t : derives G (Le Zero t).
Proof. exact (all_elim G _ t (closed G _ zero_all)). Defined.
Definition reflexive_all : derives [] (All (Le (Var 0) (Var 0))).
Proof.
  apply induct;[constructor| |].
  - eapply backward;[apply arithmetic,order_zero|apply eq_reflexivity].
  - apply all_intro,imp_intro;cbn [subst_formula next_subst subst_term].
    eapply backward;[apply arithmetic,order_successor|apply or_right,eq_reflexivity].
Defined.
Definition reflexive G t : derives G (Le t t).
Proof. exact (all_elim G _ t (closed G _ reflexive_all)). Defined.
Definition successor_right G s t (d:derives G (Le s t)) : derives G (Le s (Succ t)).
Proof. eapply backward;[apply arithmetic,order_successor|apply or_left;exact d]. Defined.
Lemma next_shift t : subst_term next_subst (shift_term t)=shift_term t.
Proof. induction t;cbn [shift_term rename_term subst_term next_subst] in *;
  rewrite ?IHt,?IHt1,?IHt2;reflexivity. Qed.

Definition transitive_all s t : derives [] (All
  (Imp (Le (shift_term s) (shift_term t))
    (Imp (Le (shift_term t) (Var 0)) (Le (shift_term s) (Var 0))))).
Proof.
  apply induct;[repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite !instantiate_shift_term.
    apply imp_intro,imp_intro.
    eapply right_equality.
    + eapply forward;[apply arithmetic,order_zero|apply here].
    + apply under,here.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst].
    rewrite !next_shift;apply imp_intro,imp_intro.
    eapply or_elim.
    + eapply forward;[apply arithmetic,order_successor|apply here].
    + apply successor_right;eapply imp_elim;[eapply imp_elim|apply here].
      * apply under,under,under,here.
      * apply under,under,here.
    + eapply right_equality;[apply here|apply under,under,here].
Defined.
Definition transitive G s t u (a:derives G (Le s t)) (b:derives G (Le t u)) :
  derives G (Le s u).
Proof.
  pose proof (all_elim G _ u (closed G _ (transitive_all s t))) as H.
  cbn [inst subst_formula subst_term replace_zero] in H.
  rewrite !instantiate_shift_term in H;exact (imp_elim _ _ _ (imp_elim _ _ _ H a) b).
Defined.
End ArithmeticOrderDeductions.
Print Assumptions ArithmeticOrderDeductions.zero.
Print Assumptions ArithmeticOrderDeductions.reflexive.
Print Assumptions ArithmeticOrderDeductions.transitive.
