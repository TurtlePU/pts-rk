(** The numerical action of inserting one de Bruijn variable. The ordered
    insertion square is proved in EA, not discharged by native arithmetic. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.
Module ArithmeticIndexBump.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.
Definition bump k i u:=Or (And (Le (Succ i) k) (Eq u i)) (And (Le k i) (Eq u (Succ i))).
Lemma bump_bounded k i u : bounded (bump k i u).
Proof. repeat constructor. Qed.
Lemma bump_rename k i u f : rename_formula f (bump k i u)=
  bump (rename_term f k) (rename_term f i) (rename_term f u).
Proof. reflexivity. Qed.
Lemma bump_subst k i u s : subst_formula s (bump k i u)=
  bump (subst_term s k) (subst_term s i) (subst_term s u).
Proof. reflexivity. Qed.
Definition input_equal G k i j u (E:derives G (Eq i j)) (H:derives G (bump k i u)) : derives G (bump k j u).
Proof.
  pose proof (eq_subst G i j (bump (shift_term k) (Var 0) (shift_term u))) as D.
  unfold inst in D;rewrite !bump_subst in D;cbn [subst_term replace_zero] in D;
    rewrite !instantiate_shift_term in D;exact (D E H).
Defined.
Definition below_value G k i u (HB:derives G (Le (Succ i) k)) (H:derives G (bump k i u)) : derives G (Eq u i).
Proof.
  eapply or_elim;[exact H|eapply and_right;apply here|].
  apply false_elim;eapply imp_elim;[apply successor_impossible|].
  eapply transitive;[apply under;exact HB|eapply and_left;apply here].
Defined.
Definition above_value G k i u (HB:derives G (Le k i)) (H:derives G (bump k i u)) : derives G (Eq u (Succ i)).
Proof.
  eapply or_elim;[exact H| |eapply and_right;apply here].
  apply false_elim;eapply imp_elim;[apply successor_impossible|].
  eapply transitive;[eapply and_left;apply here|apply under;exact HB].
Defined.
Definition square_below G k j i a b u v (HK:derives G (Le k j)) (HI:derives G (Le (Succ i) k))
  (H1:derives G (bump j i a)) (H2:derives G (bump k a u))
  (H3:derives G (bump k i b)) (H4:derives G (bump (Succ j) b v)) : derives G (Eq u v).
Proof.
  pose proof (below_value G j i a (transitive _ _ _ _ HI HK) H1) as HA.
  pose proof (below_value G k i b HI H3) as HB.
  eapply ArithmeticEquality.transitivity.
  - eapply below_value;[exact HI|eapply input_equal;[exact HA|exact H2]].
  - apply symmetry;eapply below_value.
    + apply successor_right;eapply transitive;[exact HI|exact HK].
    + eapply input_equal;[exact HB|exact H4].
Defined.
Definition square_middle G k j i a b u v (HK:derives G (Le k i)) (HI:derives G (Le (Succ i) j))
  (H1:derives G (bump j i a)) (H2:derives G (bump k a u))
  (H3:derives G (bump k i b)) (H4:derives G (bump (Succ j) b v)) : derives G (Eq u v).
Proof.
  pose proof (below_value G j i a HI H1) as HA.
  pose proof (above_value G k i b HK H3) as HB.
  eapply ArithmeticEquality.transitivity.
  - eapply above_value;[exact HK|eapply input_equal;[exact HA|exact H2]].
  - apply symmetry;eapply below_value.
    + apply successor_monotone;exact HI.
    + eapply input_equal;[exact HB|exact H4].
Defined.
Definition square_above G k j i a b u v (HK:derives G (Le k j)) (HI:derives G (Le j i))
  (H1:derives G (bump j i a)) (H2:derives G (bump k a u))
  (H3:derives G (bump k i b)) (H4:derives G (bump (Succ j) b v)) : derives G (Eq u v).
Proof.
  pose proof (above_value G j i a HI H1) as HA.
  pose proof (above_value G k i b (transitive _ _ _ _ HK HI) H3) as HB.
  eapply ArithmeticEquality.transitivity.
  - eapply above_value.
    + apply successor_right;eapply transitive;[exact HK|exact HI].
    + eapply input_equal;[exact HA|exact H2].
  - apply symmetry;eapply above_value.
    + apply successor_monotone;exact HI.
    + eapply input_equal;[exact HB|exact H4].
Defined.
Definition square G k j i a b u v (HK:derives G (Le k j))
  (H1:derives G (bump j i a)) (H2:derives G (bump k a u))
  (H3:derives G (bump k i b)) (H4:derives G (bump (Succ j) b v)) : derives G (Eq u v).
Proof.
  eapply or_elim;[apply (compare G j i)| |].
  - eapply square_above;[apply under;exact HK|apply here|apply under;exact H1|apply under;exact H2|
      apply under;exact H3|apply under;exact H4].
  - eapply or_elim;[apply compare with (s:=k) (t:=i)| |].
    + eapply square_middle;[apply here|apply under,here|apply under,under;exact H1|apply under,under;exact H2|
        apply under,under;exact H3|apply under,under;exact H4].
    + eapply square_below;[apply under,under;exact HK|apply here|apply under,under;exact H1|apply under,under;exact H2|
        apply under,under;exact H3|apply under,under;exact H4].
Defined.
End ArithmeticIndexBump.
Print Assumptions ArithmeticIndexBump.square.
