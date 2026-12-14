(** Monotonicity of the explicit even/odd half relation, proved inside EA.
    No native division theorem supplies an object-language deduction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticHalvingDeductions.
Module ArithmeticHalvingOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticHalvingDeductions.ArithmeticHalvingDeductions.
Definition lower G p h (H:derives G (half p h)) : derives G (Le (Add h h) p).
Proof.
  eapply or_elim;[exact H| |].
  - eapply right_equality;[apply symmetry,here|apply reflexive].
  - eapply right_equality;[apply symmetry,here|apply successor_right,reflexive].
Defined.
Definition upper G p h (H:derives G (half p h)) : derives G (Le p (Succ (Add h h))).
Proof.
  eapply or_elim;[exact H| |].
  - eapply left_equality;[apply symmetry,here|apply successor_right,reflexive].
  - eapply left_equality;[apply symmetry,here|apply reflexive].
Defined.
Definition double_cancel G h k (H:derives G (Le (Add h h) (Succ (Add k k)))) : derives G (Le h k).
Proof.
  eapply or_elim;[apply compare|apply here|apply false_elim].
  eapply imp_elim;[apply successor_impossible|].
  eapply left_equality;[apply double_successor|].
  eapply ArithmeticOrderDeductions.transitive.
  - apply ArithmeticAdditionOrder.monotone;apply here.
  - apply under;exact H.
Defined.
Definition monotone G p q h k (P:derives G (half p h)) (Q:derives G (half q k))
  (H:derives G (Le p q)) : derives G (Le h k).
Proof.
  apply double_cancel;eapply ArithmeticOrderDeductions.transitive;[apply lower;exact P|].
  eapply ArithmeticOrderDeductions.transitive;[exact H|apply upper;exact Q].
Defined.
Theorem standard_half p h : (p=h+h \/ p=S (h+h))<->h=p/2.
Proof.
  split.
  - intros [H|H].
    + eapply Nat.div_unique with (r:=0);lia.
    + eapply Nat.div_unique with (r:=1);lia.
  - intro H;pose proof (Nat.div_mod p 2 ltac:(lia));pose proof (Nat.mod_upper_bound p 2 ltac:(lia));lia.
Qed.
Theorem half_meaning p h v : holds v (half p h)<->term_value v h=term_value v p/2.
Proof. cbn [half holds term_value];apply standard_half. Qed.
End ArithmeticHalvingOrder.
Print Assumptions ArithmeticHalvingOrder.monotone.
Print Assumptions ArithmeticHalvingOrder.half_meaning.
