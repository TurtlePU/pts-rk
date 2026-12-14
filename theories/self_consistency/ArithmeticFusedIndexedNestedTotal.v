(** Restart the independent original typing induction on the returned body using the fully paid physical argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedNestedRestart ArithmeticFusedIndexedNestedSelection ArithmeticFusedGradedFunding ArithmeticFusedPhysicalPrices ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureBinderChoice ArithmeticCallSyntax ArithmeticOffsetShiftEnvelopes ArithmeticWorkerBodyRankOneResult ArithmeticFusedCapturedMemory ArithmeticFusedCapturedSlots ArithmeticFusedEnvironmentWidth ArithmeticTypingOffsetParameters ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypingOffsetSetup ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier ArithmeticFusedMemoryCall ArithmeticFusedResidualResult ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidRows ArithmeticFusedGradedLookup ArithmeticFusedFramedFunding ArithmeticFusedFramedPhysical
 ArithmeticFusedFramedSetup ArithmeticFusedFramedRowsDispatch ArithmeticFusedIndexedNestedStartup ArithmeticFusedIndexedNestedActivation
 ArithmeticFusedIndexedNestedAppend ArithmeticFusedIndexedSlots ArithmeticFusedIndexedSlotsPhysical ArithmeticFusedLambdaRankRecovery
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameSyntax ArithmeticFusedCapturedContractionBody ArithmeticFusedCapturedSlotOriginReturn
 ArithmeticWorkerBodyParallelResetGrade ArithmeticTypingRowDescent.
Module ArithmeticFusedIndexedNestedTotal.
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
Local Abbreviation rn:=rename_term.
Lemma price_ren x f:rn f (ArithmeticFusedFramedFunding.price0 x)=ArithmeticFusedFramedFunding.price0 (rn f x).
Proof. unfold ArithmeticFusedFramedFunding.price0,ArithmeticFusedFramedFunding.width0;cbn [rename_term];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;
 cbn [rename_term];rewrite ArithmeticTypedModelSyntax.normal_limit_rename,ArithmeticFusedReentryCarrier.terminal_ren;reflexivity. Qed.
Lemma seed_ren s f:rn f (seed0 s)=seed0 (move_setup f s).
Proof. unfold ArithmeticFusedFramedFunding.seed,ArithmeticFusedPhysicalPrices.prefix_bound,ArithmeticFusedFutureObserverChoice.context_head;
 cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename,ArithmeticOffsetShiftEnvelopes.exponent_rename,price_ren,ArithmeticFusedCapturedNumerics.carrier_ren;
 cbn [map rename_term];rewrite ArithmeticFusedFutureBinderChoice.data_ren;reflexivity. Qed.
Lemma prev_ren s v e f:W.ren f (prev s v e)=prev (move_setup f s)(move_frame f v)(rn f e).
Proof. unfold W.ren;cbn [W.core W.root W.reach W.price ArithmeticFusedFutureGuardedFrame.worlds];
 rewrite target_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Definition total G O s v w z P0 fn q k CT E ann tm B0 r Cod a av b bv X0 Y u arg T
 g PF e x V
 (ready:C.ready G s v w z) (outer:derives G (Le g (x0 s)))
 (hold:derives G (Le (Add (N O) e) (remaining v)))
 (cur:derives G (ArithmeticFusedGradedLookup.state (target s) (seed0 s) (grade O g) (depth v) (context v)))
 (call:I.inputs G O s v X0 Y u)
 (orig:derives G (B.point O (low s) (interpretation s) P0 (P.target s v) (worlds s v)
  (bound s) (tick v) (seed0 s) (grade O (Succ g)) (depth v) (context v) fn (pi X0 Y) q k CT E (lam ann tm) B0))
 (formed:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k CT ann tm B0 r Cod a av b bv))
 (operand:derives G (ArithmeticFusedResidualResult.point (local s v) (worlds s v) (seed0 s) (grade O (Succ g)) arg T u X0))
 (methods:forall H i,ArithmeticFusedZeroFrameWitnesses.move G H i->forall rs ns sel rt nt wt it,
   let ss:=move_setup i s in let vv:=move_frame i v in let ob:=rename_parameters i O in
   let phase:=P.phase ob ss vv (Succ (rn i k)) (ext (rn i CT) (rn i ann)) rs ns sel rt nt wt it in
   let pp:=A.parameters ob ss vv (F.terminal phase) (rn i g) in
   ArithmeticFusedFramedSetup.ready H phase pp->D.critical H (R.remembered ob (R.F.ren i PF)) (phase,pp) (rn i e))
 (ret:derives G (B.returned O (low s) (interpretation s) P0 (P.target s v) (worlds s v) (bound s) (Succ q) (tick v)
  (seed0 s) (grade O (Succ g)) (Succ k) (ext CT ann) (depth v) (context v) (ext E u) tm Cod b r x V)):
 derives G (X.result (prev s v e) (seed0 s) (grade O g) (depth v) (context v) x V).
Proof.
 eapply (ArithmeticFusedIndexedNestedSelection.choose G O s v).
 intros H i mv rs ns sel rt nt wt it source_model terminal_model.
 rewrite X.result_ren,prev_ren,seed_ren.
 pose proof (mv _ cur) as cr;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren,seed_ren in cr.
 pose proof (mv _ operand) as op;rewrite ArithmeticFusedResidualResult.point_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,seed_ren in op.
 pose proof (mv _ orig) as body;unfold B.point in body;cbn [rename_formula] in body.
 rewrite ArithmeticFusedCapturedMemory.origin_point_ren,ArithmeticFusedCapturedSlots.slots_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,
  interp_ren,P.target_ren,seed_ren,!ArithmeticBinaryConstructors.binary_rename in body.
 pose proof (mv _ ret) as rr;unfold B.returned in rr;cbn [rename_formula] in rr.
 rewrite ArithmeticFusedCapturedMemory.answer_point_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename,B.origin_ren,
  P.target_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,interp_ren,seed_ren,!ArithmeticBinaryConstructors.binary_rename in rr.
 pose proof (mv _ outer) as gr;cbn [rename_formula] in gr;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in gr.
 pose proof (mv _ formed) as ff;rewrite ArithmeticWorkerBodyParallelResetGrade.fields_rename in ff.
 eapply (ArithmeticFusedIndexedNestedRestart.at_models H (rename_parameters i O) (move_setup i s)(move_frame i v)(rn i w)(rn i z)
 (ArithmeticTypingOffsetParameters.rename_parameters i P0)(rn i fn)(rn i q)(rn i k)(rn i CT)(rn i E)(rn i ann)(rn i tm)(rn i B0)(rn i r)
 (rn i Cod)(rn i a)(rn i av)(rn i b)(rn i bv)(rn i X0)(rn i Y)(rn i u)(rn i arg)(rn i T) rs ns sel rt nt wt it (rn i g)(R.F.ren i PF)(rn i e)(rn i x)(rn i V)).
 - exact (C.transport _ _ i _ _ _ _ mv ready).
 - exact gr.
 - exact (mv _ hold).
 - exact cr.
 - exact (I.transfer _ _ i _ _ _ _ _ _ mv call).
 - exact body.
 - exact ff.
 - exact op.
 - exact source_model.
 - exact terminal_model.
 - exact (methods H i mv rs ns sel rt nt wt it).
 - exact rr.
Defined.
End ArithmeticFusedIndexedNestedTotal.
Print Assumptions ArithmeticFusedIndexedNestedTotal.total.
