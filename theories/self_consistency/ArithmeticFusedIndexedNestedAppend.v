(** Install the computed argument in the original closure, then move its actual slots to the frozen worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedCompletion ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics
 ArithmeticFusedCapturedContractionBody ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedCapturedSlots ArithmeticFusedMemoryCall
 ArithmeticFusedResidualResult ArithmeticFusedIndexedSlots ArithmeticFusedIndexedSlotsPromotion ArithmeticFusedIndexedSlotsOrigin
 ArithmeticFusedIndexedSlotsWindow ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidRowsLookup ArithmeticFusedFramedReprice
 ArithmeticWorkerBodyParallelResetGrade ArithmeticTypingRowDescent ArithmeticFusedClosureEnvironment.
Module ArithmeticFusedIndexedNestedAppend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module S:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module Z:=ArithmeticFusedIndexedSlotsWindow.ArithmeticFusedIndexedSlotsWindow.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H0:=ArithmeticFusedIndexedSlotsPromotion.ArithmeticFusedIndexedSlotsPromotion.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module I:=ArithmeticFusedMemoryCall.ArithmeticFusedMemoryCall.
Local Abbreviation low s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation dst:=ArithmeticFusedCapturedPrefix.target.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation grade:=S.absolute.
Local Abbreviation N:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition freeze G O s v w z seed0 g h price0 K P q k CT E (ready:C.ready G s v w z)
 (models:derives G (H0.models (low s) K)) (paid:derives G (Le h (remaining v)))
 (env:derives G (ArithmeticFusedClosureEnvironment.enveloped O P (dst s v) (low s) (bound s) q k CT (depth v) (context v) E))
 (slots:derives G (ArithmeticFusedCapturedSlots.slots (low s) (interpretation s) (worlds s v) seed0 (grade O (Succ g)) (depth v) (context v) E)):
 derives G (X.slots O K (W.Parameters (target s) (target_depth v) h price0) seed0 (Add (grade O g) (N O)) k CT (depth v) (context v) E).
Proof.
 pose (st:=C.facts ready C.Started).
 pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st).
 pose proof (ArithmeticFusedPrepaidRowsLookup.physical_joint G O P s v w z ready q k CT E env) as joint.
 pose proof (ArithmeticFusedIndexedSlotsOrigin.from_universal _ _ _ _ _ _ _ _ _ _ _ _ _ mk joint slots) as old.
 assert (grade_fit:derives G (Le (Add (grade O g) (N O)) (grade O (Succ g)))).
 { eapply right_equality;[apply symmetry,S.strict|apply ArithmeticAdditionOrder.right_monotone,ArithmeticOrderDeductions.successor_right,reflexive]. }
 pose proof (Z.shrink G O (low s) (target s) (target_depth v) (W.price (worlds s v)) seed0 h (remaining v)
  (Add (grade O g) (N O)) (grade O (Succ g)) k CT (depth v) (context v) E paid grade_fit old) as shrunk.
 pose (src:=W.Parameters (target s) (target_depth v) h (W.price (worlds s v))).
 eapply (ArithmeticFusedFramedReprice.slots G O K src price0 seed0 _ k CT (depth v) (context v) E).
 - pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v (C.price_eq ready) (C.bound_eq ready) st) as root;field root.
 - eapply H0.promote;[exact models|exact joint|exact shrunk].
Defined.
Definition actual G O s v w z seed0 g h pr K P fn q k CT E ann tm B r Cod a av b bv X0 Y u arg T
 (ready:C.ready G s v w z) (models:derives G (H0.models (low s) K)) (paid:derives G (Le h (remaining v)))
 (call:I.inputs G O s v X0 Y u)
 (orig:derives G (ArithmeticFusedCapturedSlotOriginReturn.point O (low s) (interpretation s) P (dst s v) (worlds s v)
  (bound s) (tick v) seed0 (grade O (Succ g)) (depth v) (context v) fn (pi X0 Y) q k CT E (lam ann tm) B))
 (formed:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k CT ann tm B r Cod a av b bv))
 (operand:derives G (ArithmeticFusedResidualResult.point (local s v) (worlds s v) seed0 (grade O (Succ g)) arg T u X0)):
 derives G (X.slots O K (W.Parameters (target s) (target_depth v) h pr) seed0 (Add (grade O g) (N O)) (Succ k) (ext CT ann) (depth v) (context v) (ext E u)).
Proof.
 pose (st:=C.facts ready C.Started).
 eapply (freeze G O s v w z seed0 g h pr K P (Succ q));[exact ready|exact models|exact paid| |].
 - eapply (ArithmeticFusedCapturedContractionBody.envelope G O P s v fn q k CT E ann tm B r Cod a av b bv X0 Y u);
   [exact (I.activation call)|exact (I.size call)|eapply and_left;exact orig|exact formed|exact (I.initial call)|
    exact (I.reserve call)|exact (I.argument call)|exact (I.product_price call)].
 - eapply (ArithmeticFusedCapturedSlots.append _ (low s) (interpretation s) (worlds s v) seed0 (grade O (Succ g)) (depth v) (context v) E u X0);
   [exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ st)|exact (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ st)|
   eapply and_right;exact orig|field (and_left _ _ _ (and_left _ _ _ operand))|field (and_right _ _ _ operand)].
Defined.
End ArithmeticFusedIndexedNestedAppend.
Print Assumptions ArithmeticFusedIndexedNestedAppend.actual.
