(** Evaluate the closed affine iteration rate without expanding its duplicated
    logarithmic arguments. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticPolynomialTermEnvelope ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticJointWorkerIteration ArithmeticJointWorkerData ArithmeticBoundedWorkerLimits ArithmeticWorkerRootReset ArithmeticSourceDepthExport ArithmeticBoundedWorkerDataEnvelope ArithmeticBetaRootResources ArithmeticIdentityLogarithmicBounds.
Module ArithmeticGuardedWorkerRate.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticPolynomialTermEnvelope.ArithmeticPolynomialTermEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Lemma level_depth k x:depth(level k x)=2*k+depth x.
Proof. induction k;[reflexivity|cbn [level];unfold ArithmeticPairEnvelope.next;cbn [depth];rewrite Nat.max_id,IHk;lia]. Qed.
Lemma depth_rate:depth(ArithmeticJointWorkerData.logarithm (Var 0))=100.
Proof.
 unfold ArithmeticJointWorkerData.logarithm,ArithmeticBoundedWorkerDataEnvelope.logarithm,ArithmeticBoundedWorkerDataEnvelope.common_log,
 ArithmeticBoundedWorkerDataEnvelope.lift_log,ArithmeticBoundedWorkerDataEnvelope.beta_log,ArithmeticBoundedWorkerDataEnvelope.initial_log,
 ArithmeticBoundedWorkerLimits.root_exponent,ArithmeticWorkerRootReset.root_exponent,ArithmeticSourceDepthExport.budget,ArithmeticBetaRootResources.exponent,ArithmeticBetaRootResources.pad,ArithmeticIdentityLogarithmicBounds.logarithm.
 repeat first [rewrite level_depth|progress cbn [depth]];vm_compute;reflexivity.
Qed.
Lemma numeric:ArithmeticJointWorkerIteration.rate=ArithmeticTreeCodes.numeral 400.
Proof. unfold ArithmeticJointWorkerIteration.rate,affine_rate;rewrite depth_rate;reflexivity. Qed.
End ArithmeticGuardedWorkerRate.
