(** A single storage ceiling for all four next-worker models throughout the
    reserved iteration. It is separate from recursive worker/context data. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticFiniteSetActions ArithmeticTypingOffsetTableBounds
 ArithmeticHereditaryNormalSetup ArithmeticJointWorkerData ArithmeticJointWorkerHelpers ArithmeticJointWorkerHelperModels
 ArithmeticJointWorkerIteration ArithmeticJointWorkerReserve ArithmeticSupportedLiftReserve ArithmeticSupportedLiftModelResult.
Module ArithmeticJointWorkerStorage.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Definition ceiling V D:=ArithmeticFiniteSetActions.capacity (Succ (Add V (Add V (Add D V)))).
Definition reserved B b h:=ceiling (ArithmeticJointWorkerReserve.helper_limit B b h h) (ArithmeticJointWorkerReserve.data_limit b h).
Definition from_bounds G N L C V D
 (HS:derives G (Le (ArithmeticJointWorkerHelpers.syntax N L (ArithmeticJointWorkerData.next_data N L C)) V))
 (HN:derives G (Le (ArithmeticJointWorkerHelpers.normal N (ArithmeticJointWorkerData.next_data N L C)) V))
 (HE:derives G (Le (ArithmeticJointWorkerHelpers.entry N (ArithmeticJointWorkerData.next_data N L C)) V))
 (HD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D)) :
 derives G (Le (ArithmeticSupportedLiftModelResult.storage N L C) (ceiling V D)).
Proof.
 apply ArithmeticTypingOffsetTableBounds.capacity_monotone.
 apply ArithmeticAdditionOrder.monotone;[exact HS|].
 apply ArithmeticAdditionOrder.monotone;[exact HN|].
 apply ArithmeticAdditionOrder.monotone;[exact HD|exact HE].
Defined.
Definition uniform G N B b i h L C
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HI:derives G (Le (Succ i) h))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b i) L))
 (HN:derives G (envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (HC:derives G (envelope L C))
 (HH:derives G (ArithmeticJointWorkerReserve.helpers B b h i N)) :
 derives G (Le (ArithmeticSupportedLiftModelResult.storage N L C) (reserved B b h)).
Proof.
 pose proof (ArithmeticJointWorkerReserve.step G N B b i h L C Zero Zero Zero Zero HB HL HI HS HN HC HH) as HP.
 pose proof (and_right _ _ _ HP) as HK.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G B b h (Succ i) h HI) as HM.
 apply from_bounds.
 - eapply transitive;[eapply and_left;exact HK|exact HM].
 - eapply transitive;[eapply and_left;eapply and_right;exact HK|exact HM].
 - eapply transitive;[do 2 eapply and_right;exact HK|exact HM].
 - eapply and_left;exact HP.
Defined.
End ArithmeticJointWorkerStorage.
Print Assumptions ArithmeticJointWorkerStorage.from_bounds.
Print Assumptions ArithmeticJointWorkerStorage.uniform.
