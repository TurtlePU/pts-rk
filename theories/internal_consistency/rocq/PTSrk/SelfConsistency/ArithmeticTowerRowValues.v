(** Exact zero and successor values of arbitrary accepted supplied-tower rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax.
Module ArithmeticTowerRowValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.
Definition zero_value G T b M v (HV:derives G (value T b M Zero v)) : derives G (Eq v two).
Proof.
  eapply or_elim;[exact HV|eapply and_right;apply here|].
  eapply ex_elim;[apply here|].
  apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|].
  apply symmetry;eapply and_left;eapply and_right;apply here.
Defined.
Definition link_successor G T b M i v a (HL:derives G (link T b M (Succ i) v))
  (HD:derives G (digitF T b i a)) : derives G (Eq v (Exp a)).
Proof.
  pose proof (renaming _ _ S HD) as PD;rewrite bounded_digit_rename in PD.
  eapply ex_elim;[exact HL|].
  match goal with |-derives ?C _=>assert (DJ:derives C (digitF (shift_term T) (shift_term b) (Var 0) (shift_term a))) by
    (eapply digit_index;[eapply imp_elim;[apply arithmetic,successor_injective|
      eapply and_left;eapply and_right;apply here]|apply under;exact PD]);
    pose proof (renaming _ _ S DJ) as PJ;rewrite bounded_digit_rename in PJ end.
  eapply ex_elim;[eapply and_right;eapply and_right;apply here|].
  unfold shift_formula;cbn [rename_formula rename_term].
  eapply transitivity;[eapply and_right;eapply and_right;apply here|].
  apply exponential;eapply digit_unique;[eapply and_left;eapply and_right;apply here|apply under;exact PJ].
Defined.
Definition successor_value G T b M i v a (HV:derives G (value T b M (Succ i) v))
  (HD:derives G (digitF T b i a)) : derives G (Eq v (Exp a)).
Proof.
  eapply or_elim;[exact HV| |].
  - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply and_left;apply here].
  - eapply link_successor;[apply here|apply under;exact HD].
Defined.
Definition initial G h M b T v (HS:derives G (segment h M b T))
  (HD:derives G (digitF T b Zero v)) : derives G (Eq v two).
Proof.
  eapply zero_value;eapply and_right;eapply node_value;
    [eapply segment_node;[exact HS|apply zero]|exact HD].
Defined.
Definition successor G h M b T i v a (HS:derives G (segment h M b T))
  (HI:derives G (Le (Succ i) h)) (HV:derives G (digitF T b (Succ i) v))
  (HA:derives G (digitF T b i a)) : derives G (Eq v (Exp a)).
Proof.
  eapply successor_value;[eapply and_right;eapply node_value;
    [eapply segment_node;[exact HS|exact HI]|exact HV]|exact HA].
Defined.
End ArithmeticTowerRowValues.
Print Assumptions ArithmeticTowerRowValues.initial.
Print Assumptions ArithmeticTowerRowValues.successor.
