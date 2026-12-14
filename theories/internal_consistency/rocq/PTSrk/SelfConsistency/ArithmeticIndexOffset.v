(** The numerical action of inserting a finite offset. Adjacent offsets
    induce the original single-variable index bump, proved inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticIndexBump.
Module ArithmeticIndexOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.
Definition offset k d i u:=Or (And (Le (Succ i) k) (Eq u i)) (And (Le k i) (Eq u (Add i d))).
Lemma offset_bounded k d i u : bounded (offset k d i u).
Proof. repeat constructor. Qed.
Lemma offset_rename k d i u f : rename_formula f (offset k d i u)=
  offset (rename_term f k) (rename_term f d) (rename_term f i) (rename_term f u).
Proof. reflexivity. Qed.
Lemma offset_subst k d i u s : subst_formula s (offset k d i u)=
  offset (subst_term s k) (subst_term s d) (subst_term s i) (subst_term s u).
Proof. reflexivity. Qed.
Definition input_equal G k d i j u (E:derives G (Eq i j)) (H:derives G (offset k d i u)) : derives G (offset k d j u).
Proof.
  pose proof (eq_subst G i j (offset (shift_term k) (shift_term d) (Var 0) (shift_term u))) as D.
  unfold inst in D;rewrite !offset_subst in D;cbn [subst_term replace_zero] in D;
    rewrite !instantiate_shift_term in D;exact (D E H).
Defined.
Definition below_value G k d i u (HB:derives G (Le (Succ i) k)) (H:derives G (offset k d i u)) : derives G (Eq u i).
Proof.
  eapply or_elim;[exact H|eapply and_right;apply here|].
  apply false_elim;eapply imp_elim;[apply successor_impossible|].
  eapply transitive;[apply under;exact HB|eapply and_left;apply here].
Defined.
Definition above_value G k d i u (HB:derives G (Le k i)) (H:derives G (offset k d i u)) : derives G (Eq u (Add i d)).
Proof.
  eapply or_elim;[exact H| |eapply and_right;apply here].
  apply false_elim;eapply imp_elim;[apply successor_impossible|].
  eapply transitive;[eapply and_left;apply here|apply under;exact HB].
Defined.
Definition adjacent G k d i u v (HU:derives G (offset k d i u)) (HV:derives G (offset k (Succ d) i v)) :
 derives G (ArithmeticIndexBump.bump k u v).
Proof.
 eapply or_elim;[apply (compare G k i)| |].
 - match goal with |-derives ?C _=>
   pose proof (above_value C k d i u (here _ _) (under _ _ _ HU)) as EU;
   pose proof (above_value C k (Succ d) i v (here _ _) (under _ _ _ HV)) as EV end.
   apply or_right,and_intro.
   + eapply right_equality;[apply symmetry;exact EU|].
     eapply transitive;[apply here|apply ArithmeticAdditionCancellation.extend_right].
   + eapply ArithmeticEquality.transitivity;[exact EV|].
     eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor,symmetry;exact EU].
 - match goal with |-derives ?C _=>
   pose proof (below_value C k d i u (here _ _) (under _ _ _ HU)) as EU;
   pose proof (below_value C k (Succ d) i v (here _ _) (under _ _ _ HV)) as EV end.
   apply or_left,and_intro.
   + eapply left_equality;[apply successor,symmetry;exact EU|apply here].
   + eapply ArithmeticEquality.transitivity;[exact EV|apply symmetry;exact EU].
Defined.
End ArithmeticIndexOffset.
Print Assumptions ArithmeticIndexOffset.adjacent.
