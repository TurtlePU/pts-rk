(** Initialize the permanent family and its funded window on an original single substitution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOuterRun ArithmeticFusedOuterPhysicalDispatch ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterBinderInputs ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureFamilyInstance ArithmeticFusedPrepaidBudgetScale ArithmeticFusedFramedFunding ArithmeticFusedIndexedMemoryDispatch ArithmeticFusedMemorySource ArithmeticFusedBetaReset ArithmeticHereditaryNormalSyntax ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFusedSourceRange ArithmeticTypingRowDescent ArithmeticFusedZeroFrameWitnesses ArithmeticFusedOuterGrade ArithmeticFusedOuterSetup ArithmeticFusedMemoryHorizon ArithmeticFusedFutureSingleRoot ArithmeticFusedApplicationRange ArithmeticFusedFutureWindow ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureGuardedFrame ArithmeticOrderDeductions StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticRelativeModelCarrier ArithmeticTypingContext
 ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSingleOperations ArithmeticTypingShiftSetup ArithmeticTypedInsertion
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticJointEnvironment ArithmeticFusedFutureSourceMemory
 ArithmeticFusedSingleFields ArithmeticFusedFutureSingleSource ArithmeticFusedFuturePhysicalChild ArithmeticFusedFuturePhysicalRoot ArithmeticFusedFutureSourceObserver ArithmeticFusedFutureCommonObserver ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureLiftedBudget ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedWorkerRow ArithmeticFusedZeroSelection ArithmeticRetainedLambdaMemory.
Module ArithmeticFusedOuterSingle.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext x y:=(binary GExtend x y).
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Section Single.
Variables (G:list formula) (H:ArithmeticTypedSingleSetup.parameters) (n D A u g i en e:term)
 (W:ArithmeticWorkerConstructionSetup.parameters) (maps:ArithmeticOffsetEnvironmentSetup.parameters) (a:ArithmeticFusedFutureBinderChoice.tables)
 (R0 Nc Rw Iw:term) (q:nat->term).
Let O:=ArithmeticTypedSingleSetup.new_source H. Let T:=ArithmeticTypedSingleSetup.target H.
Let cash:=ArithmeticFusedMemoryHorizon.reach O T e. Let h:=ArithmeticFusedMemoryHorizon.horizon O T e.
Let k:=Succ n. Let X:=ext D A. Let Z:=ext en u. Let sr:=ArithmeticTypedSingleSetup.source_transport H.
Let z:=ArithmeticFusedSingleFields.limit (ArithmeticTypingShiftSetup.context_bound sr) n A u.
Let low:=ArithmeticFusedFutureSourceObserver.prefix (ArithmeticFusedFutureBinderChoice.source O) h R0 Nc q.
Let S:=ArithmeticFusedFutureCommonObserver.observer low Zero Rw Iw.
Let w:=ArithmeticFusedFuturePhysicalRoot.basis O T T S k n Z. Let width:=ArithmeticFusedFutureLiftedBudget.width w h.
Let m:=ArithmeticFusedFutureLiftedBudget.m w h. Let credit:=ArithmeticFusedFuturePhysicalAssembly.credit_limit m.
Let K:=ArithmeticWorkerConstructionSetup.source W.
Let s:=ArithmeticFusedFutureFrameEntries.Setup O K W maps a R0 Nc Rw Iw q X D width m credit h.
Let v:=ArithmeticFusedFuturePhysicalRoot.frame s k n Z z.
Variables (mh:derives G (ArithmeticTypedSingleSetup.conditions H)) (input:derives G (ArithmeticTypedSingleFrame.frame H one n D A u g i en))
 (si:derives G (ArithmeticTypingOffsetSetup.conditions low)) (ms:derives G (conditions S))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded maps W width h)) (chosen:derives G (ArithmeticFusedFutureBinderChoice.chosen O W X D width m credit h a)).
Let models:=ArithmeticTypedSingleSetup.models _ _ mh. Let msrc:=ArithmeticTypedLiftSetup.source_transport_model _ _ models.
Let mo:=ArithmeticTypedLiftSetup.new_source_model _ _ models. Let mt:=ArithmeticTypedLiftSetup.new_target_model _ _ models.
Let typeA:=ArithmeticTypedSingleFrame.type_typing _ _ _ _ _ _ _ _ _ _ input.
Let basebox:=ArithmeticFusedOuterSetup.box s v w.
Let start0:=ArithmeticFusedFutureSingleRoot.memory_root G H n D A u g i en h W maps a R0 Nc Rw Iw q mh input si ms fund chosen.
Definition select_window:derives G (ArithmeticFusedFutureWindow.result s v cash).
Proof. apply ArithmeticFusedMemoryHorizon.physical;[reflexivity|reflexivity|field start0]. Defined.
Definition entry_at R I (within:derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source O) R) h))
 (fit:derives G (Le I (ArithmeticFusedApplicationRange.capacity s)))
 (selected:derives G (ArithmeticFusedFutureWindow.point s v R I)):
 ArithmeticFusedFutureFamilyContext.ready G s (ArithmeticFusedFutureWindow.narrow v R I) w basebox.
Proof.
 constructor;try reflexivity.
 - intro guard;destruct guard;cbn [ArithmeticFusedFutureFamilyContext.law].
   + exact mo.
   + exact fund.
   + exact (and_right _ _ _ selected).
   + field start0.
   + unfold w,ArithmeticFusedFuturePhysicalRoot.basis;ArithmeticFusedZeroSelection.pick.
   + field start0.
   + exact (and_left _ _ _ selected).
   + eapply (ArithmeticFusedFuturePhysicalRoot.target_wf G O T T W maps a R0 Nc Rw Iw q k X n D Z h);
     first [eassumption|exact (ArithmeticFusedFutureSingleRoot.target_wf G H n D A u g i en mh input)].
   + exact within.
   + apply ArithmeticFusedOuterSetup.capacities.
 - intros m0 small;destruct (Nat.eq_dec m0 15) as [->|diff].
   + eapply transitive;[exact fit|apply ArithmeticFusedOuterSetup.insertion_room].
   + replace (ArithmeticFusedFutureFamilyInstance.coordinates (ArithmeticFusedFutureFrameEntries.physical s)
       (ArithmeticFusedFutureWindow.narrow v R I) m0) with
       (ArithmeticFusedFutureFamilyInstance.coordinates (ArithmeticFusedFutureFrameEntries.physical s) v m0).
     * apply ArithmeticFusedOuterSetup.coordinates;exact small.
     * destruct m0 as [|m0];[reflexivity|];do 14 (destruct m0 as [|m0];[reflexivity|]);lia.
Defined.
Definition entry I (fit:derives G (Le I (ArithmeticFusedApplicationRange.capacity s)))
 (selected:derives G (ArithmeticFusedFutureWindow.point s v cash I)):
 ArithmeticFusedFutureFamilyContext.ready G s (ArithmeticFusedFutureWindow.narrow v cash I) w basebox.
Proof. exact (entry_at cash I (reflexive _ _) fit selected). Defined.

(** The cash bound pays for the complete row induction. The actual observer
    queries only its requested suffix e; the two amounts occupy distinct fields. *)
Definition room : derives G (Le (ArithmeticFusedSourceRange.reserve e (ArithmeticFusedMemoryHorizon.step T)
 (ArithmeticTypingRowDescent.carrier O)) cash).
Proof.
 unfold cash,ArithmeticFusedMemoryHorizon.reach,ArithmeticFusedSourceRange.reserve.
 apply ArithmeticAdditionOrder.left_monotone,ArithmeticDigitBounds.extend_left.
Defined.
Definition within : derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source O) e) h).
Proof.
 apply ArithmeticAdditionOrder.right_monotone.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room].
Defined.
Definition requested : derives G (ArithmeticFusedFutureWindow.result s v e).
Proof.
 apply ArithmeticFusedFutureWindow.construct;[exact (and_left _ _ _ start0)|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact within].
Defined.
Definition evaluate I t B (fit:derives G (Le I (ArithmeticFusedApplicationRange.capacity s)))
 (selected:derives G (ArithmeticFusedFutureWindow.point s v e I))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticTypedSingleSetup.source H) k t))
 (ty:derives G (typing (ArithmeticTypedSingleSetup.source H) k X t B))
 (method:ArithmeticFusedOuterApplicationFamily.physical):
 derives G (ArithmeticFusedOuterBinderInputs.result T s (ArithmeticFusedFutureWindow.narrow v e I) Zero t B).
Proof.
 pose (r:=entry_at e I within fit selected).
 pose (base:=ArithmeticFusedOuterSetup.at_frame G s (ArithmeticFusedFutureWindow.narrow v e I) w basebox cash r (reflexive _ _)).
 assert (target_credit:derives G (Le (ArithmeticOffsetIdentityBudget.reserve T) width)) by (field start0).
 eapply (ArithmeticFusedOuterRun.run G s (ArithmeticFusedFutureWindow.narrow v e I) w cash basebox T t B r mt target_credit (reflexive _ _) room).
 - change (derives G (ArithmeticFusedFutureSourceMemory.memory T s v));field start0.
 - exact (ArithmeticFusedFutureSourceNormality.original G s v ArithmeticNormalizedProgram.Normal [k;t] mo
    (and_left _ _ _ start0) (ArithmeticFusedBetaReset.source_fact G H ArithmeticNormalizedProgram.Normal [k;t] mh nf)).
 - exact (ArithmeticFusedBetaReset.source_fact G H ArithmeticNormalizedProgram.Typing [k;X;t;B] mh ty).
 - exact (ArithmeticFusedOuterPhysicalDispatch.rules method G T s k n w cash basebox base mt target_credit
   ltac:(field start0) (ArithmeticFusedOuterSetup.insertion_room G s v w)).
Defined.
End Single.
End ArithmeticFusedOuterSingle.
Print Assumptions ArithmeticFusedOuterSingle.entry.
Print Assumptions ArithmeticFusedOuterSingle.select_window.
Print Assumptions ArithmeticFusedOuterSingle.evaluate.
