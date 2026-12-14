(** Every recursive Shift query fits below its original annotated parent,
    including the successor cutoff beneath a binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticPairDeductions ArithmeticTreeCodes
  ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.
Module ArithmeticShiftCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition pair_first_strict G a b c d (HA:derives G (Le (Succ a) c)) (HB:derives G (Le b d)) :
  derives G (Le (Succ (pair_term a b)) (pair_term c d)).
Proof. apply ArithmeticPairDeductions.ordered;eapply left_equality;[apply left_successor|].
  apply ArithmeticAdditionOrder.monotone;assumption. Defined.
Definition pair_first_double G a b c d (HA:derives G (Le (Succ (Succ a)) c)) (HB:derives G (Le b d)) :
  derives G (Le (Succ (Succ (pair_term a b))) (pair_term c d)).
Proof. eapply transitive;[apply successor_monotone;apply pair_first_strict;apply reflexive|].
  apply pair_first_strict;assumption. Defined.
Definition binder_payload G k a b (H:derives G (Le (Succ (Succ a)) b)) :
  derives G (Le (pair_term (Succ k) a) (pair_term k b)).
Proof.
  apply forget_successor,ArithmeticPairDeductions.ordered.
  eapply left_equality.
  - eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply successor,arithmetic,addition_successor|].
    apply successor,symmetry,left_successor.
  - apply ArithmeticAdditionOrder.right_monotone;exact H.
Defined.
Definition first_call G q k a b x y :
  derives G (Le (invoke Shift [k;a;x]) (invoke Shift [k;binary (tag q) a b;binary (tag q) x y])).
Proof.
  apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|]].
  apply pair_monotone;[apply forget_successor,first_bound|].
  apply pair_monotone;[apply forget_successor,first_bound|apply reflexive].
Defined.
Definition second_call G q k a b x y :
  derives G (Le (invoke Shift [next q k;b;y]) (invoke Shift [k;binary (tag q) a b;binary (tag q) x y])).
Proof.
  apply pair_monotone;[apply reflexive|].
  destruct q.
  - apply binder_payload,pair_first_double;[apply second_double|apply pair_monotone;[apply forget_successor,second_bound|apply reflexive]].
  - apply binder_payload,pair_first_double;[apply second_double|apply pair_monotone;[apply forget_successor,second_bound|apply reflexive]].
  - apply pair_monotone;[apply reflexive|apply pair_monotone;[apply forget_successor,second_bound|]].
    apply pair_monotone;[apply forget_successor,second_bound|apply reflexive].
Defined.
End ArithmeticShiftCallBounds.
Print Assumptions ArithmeticShiftCallBounds.first_call.
Print Assumptions ArithmeticShiftCallBounds.second_call.
