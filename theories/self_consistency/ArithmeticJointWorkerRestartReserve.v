(** A restarted call uses the existing prefix reserves. The inherited
    affine clock and the local depth are charged to the parent horizon. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionAssociativity
 ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder
 ArithmeticProductComparison ArithmeticTermTowerBounds ArithmeticJointWorkerHelpers
 ArithmeticJointWorkerIteration ArithmeticJointWorkerRestart ArithmeticJointWorkerReserve.
Module ArithmeticJointWorkerRestartReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Definition data G b i j h (HH:derives G (Le (Succ (Add i j)) h)) :
 derives G (Le
 (ArithmeticJointWorkerReserve.data_limit (ArithmeticJointWorkerIteration.budget b i) j)
 (ArithmeticJointWorkerReserve.data_limit b h)).
Proof. apply ArithmeticJointWorkerRestart.restart;exact HH. Defined.

Definition increment G b i j h (HH:derives G (Le (Succ (Add i j)) h)) :
 derives G (Le
 (ArithmeticJointWorkerReserve.increment (ArithmeticJointWorkerIteration.budget b i) j)
 (ArithmeticJointWorkerReserve.increment b h)).
Proof. apply ArithmeticTermTowerBounds.monotone,data;exact HH. Defined.

Definition helpers G B B' b i j d e h
 (HB:derives G (Le B B')) (HH:derives G (Le (Succ (Add i j)) h))
 (HD:derives G (Le d e)) : derives G (Le
 (ArithmeticJointWorkerReserve.helper_limit B (ArithmeticJointWorkerIteration.budget b i) j d)
 (ArithmeticJointWorkerReserve.helper_limit B' b h e)).
Proof.
 apply ArithmeticAdditionOrder.monotone;[exact HB|].
 apply ArithmeticProductComparison.monotone;[apply increment;exact HH|exact HD].
Defined.

Definition continued_helpers G B b i j d h
 (HH:derives G (Le (Succ (Add i j)) h)) : derives G (Le
 (ArithmeticJointWorkerReserve.helper_limit
   (ArithmeticJointWorkerReserve.helper_limit B b h i)
   (ArithmeticJointWorkerIteration.budget b i) j d)
 (ArithmeticJointWorkerReserve.helper_limit B b h (Add i d))).
Proof.
 unfold ArithmeticJointWorkerReserve.helper_limit,ArithmeticJointWorkerHelpers.reserve.
 eapply right_equality.
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
   apply addition_right,symmetry,ArithmeticMultiplicationLaws.distribute_right.
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone,
     increment;exact HH.
Defined.
End ArithmeticJointWorkerRestartReserve.
Print Assumptions ArithmeticJointWorkerRestartReserve.helpers.
Print Assumptions ArithmeticJointWorkerRestartReserve.continued_helpers.
