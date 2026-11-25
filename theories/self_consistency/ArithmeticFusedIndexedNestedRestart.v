(** Restart the independent original typing induction on the returned body using the fully paid physical argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypingOffsetSetup ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier ArithmeticFusedMemoryCall ArithmeticFusedResidualResult
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidRows ArithmeticFusedGradedLookup ArithmeticFusedFramedFunding ArithmeticFusedFramedPhysical
 ArithmeticFusedFramedSetup ArithmeticFusedFramedRowsDispatch ArithmeticFusedIndexedNestedStartup ArithmeticFusedIndexedNestedActivation
 ArithmeticFusedIndexedNestedAppend ArithmeticFusedIndexedSlots ArithmeticFusedIndexedSlotsPhysical ArithmeticFusedLambdaRankRecovery
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameSyntax ArithmeticFusedCapturedContractionBody ArithmeticFusedCapturedSlotOriginReturn
 ArithmeticWorkerBodyParallelResetGrade ArithmeticTypingRowDescent.
Module ArithmeticFusedIndexedNestedRestart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module A:=ArithmeticFusedFramedPhysical.ArithmeticFusedFramedPhysical.
Module B:=ArithmeticFusedCapturedSlotOriginReturn.ArithmeticFusedCapturedSlotOriginReturn.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module D:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module I:=ArithmeticFusedMemoryCall.ArithmeticFusedMemoryCall.
Module P:=ArithmeticFusedCapturedPrefix.ArithmeticFusedCapturedPrefix.
Module R:=ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation low s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation seed0:=ArithmeticFusedFramedFunding.seed. Local Abbreviation grade:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation prev s v e:=(W.Parameters (target s) (target_depth v) e (W.price (worlds s v))).
Local Abbreviation N:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition at_models G O s v w z P0 fn q k CT E ann tm B0 r Cod a av b bv X0 Y u arg T
 rs ns sel rt nt wt it g PF e x V
 (F0:=P.phase O s v (Succ k) (ext CT ann) rs ns sel rt nt wt it) (pp:=A.parameters O s v (F.terminal F0) g)
 (ready:C.ready G s v w z) (outer:derives G (Le g (x0 s)))
 (hold:derives G (Le (Add (N O) e) (remaining v)))
 (cur:derives G (ArithmeticFusedGradedLookup.state (target s) (seed0 s) (grade O g) (depth v) (context v)))
 (call:I.inputs G O s v X0 Y u)
 (orig:derives G (B.point O (low s) (interpretation s) P0 (P.target s v) (worlds s v)
  (bound s) (tick v) (seed0 s) (grade O (Succ g)) (depth v) (context v) fn (pi X0 Y) q k CT E (lam ann tm) B0))
 (formed:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k CT ann tm B0 r Cod a av b bv))
 (operand:derives G (ArithmeticFusedResidualResult.point (local s v) (worlds s v) (seed0 s) (grade O (Succ g)) arg T u X0))
 (source_model:derives G (ArithmeticTypingOffsetSetup.conditions (P.source O s v rs ns sel)))
 (terminal_model:derives G (ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal (x0 s)) rt nt wt it))
 (methods:ArithmeticFusedFramedSetup.ready G F0 pp->D.critical G (R.remembered O PF) (F0,pp) e)
 (ret:derives G (B.returned O (low s) (interpretation s) P0 (P.target s v) (worlds s v) (bound s) (Succ q) (tick v)
  (seed0 s) (grade O (Succ g)) (Succ k) (ext CT ann) (depth v) (context v) (ext E u) tm Cod b r x V)):
 derives G (X.result (prev s v e) (seed0 s) (grade O g) (depth v) (context v) x V).
Proof.
 pose proof (ArithmeticFusedCapturedContractionBody.inputs G O P0 s v fn q k CT E ann tm B0 r Cod a av b bv X0 Y u
  (I.activation call) (I.size call) (and_left _ _ _ orig) formed (I.initial call) (I.reserve call) (I.argument call) (I.product_price call)) as in0.
 pose (initial:=and_left _ _ _ in0).
 pose (fr:=ArithmeticFusedIndexedNestedStartup.frame G O s v P0 (Succ q) (Succ k) (ext CT ann) (ext E u) tm Cod rs ns sel rt nt wt it initial source_model terminal_model).
 pose (start:=A.ready G O s v (Succ k) (ext CT ann) rs ns sel rt nt wt it g w z _ _ _ ready fr (ltac:(field initial)) outer).
 pose (models:=ArithmeticFusedIndexedSlotsPhysical.models G s v rt nt wt it (C.facts ready C.Started)
   (ArithmeticFusedLambdaRankRecovery.models fr ArithmeticFusedZeroFrameLeaves.terminal_model)).
 eapply (ArithmeticFusedIndexedNestedActivation.result G O s v P0 (Succ q) (Succ k) (ext CT ann) (ext E u) tm Cod rs ns sel rt nt wt it g w z PF e x V (bound s) (tick v) b r);
 [exact ready|exact outer|exact initial|exact source_model|exact terminal_model|exact (methods start)|exact hold|exact cur| |eapply and_left;exact ret].
 exact (ArithmeticFusedIndexedNestedAppend.actual G O s v w z (seed0 s) g (Add (N O) e) (R.price pp) (F.terminal F0) P0 fn q k CT E ann tm B0 r Cod a av b bv X0 Y u arg T
   ready models hold call orig formed operand).
Defined.
End ArithmeticFusedIndexedNestedRestart.
Print Assumptions ArithmeticFusedIndexedNestedRestart.at_models.
