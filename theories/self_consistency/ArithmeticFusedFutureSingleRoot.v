(** The actual single substitution enters the physical rank-one worker.
    Its source well-formedness comes from the real insertion witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticRelativeModelCarrier ArithmeticTypingContext
 ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSingleOperations ArithmeticTypingShiftSetup ArithmeticTypedInsertion
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticJointEnvironment ArithmeticFusedFutureSourceMemory
 ArithmeticFusedSingleFields ArithmeticFusedFutureSingleSource ArithmeticFusedFuturePhysicalChild ArithmeticFusedFuturePhysicalRoot ArithmeticFusedFutureSourceObserver ArithmeticFusedFutureCommonObserver ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureLiftedBudget ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedWorkerRow ArithmeticFusedZeroSelection ArithmeticRetainedLambdaMemory.
Module ArithmeticFusedFutureSingleRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext x y:=(binary GExtend x y).
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Section Single.
Variables (G:list formula) (H:ArithmeticTypedSingleSetup.parameters) (n D A u g i en h:term)
 (W:ArithmeticWorkerConstructionSetup.parameters) (maps:ArithmeticOffsetEnvironmentSetup.parameters) (a:ArithmeticFusedFutureBinderChoice.tables)
 (R0 Nc Rw Iw:term) (q:nat->term).
Let O:=ArithmeticTypedSingleSetup.new_source H. Let T:=ArithmeticTypedSingleSetup.target H.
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
Definition source_wf:derives G (wf O k X).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact G (ArithmeticTypingShiftSetup.out_aux_bound sr) (normal_bound O) (ArithmeticTypingShiftSetup.out_bound sr) (syntax_bound O) (ArithmeticTypingShiftSetup.out_original sr) (syntax_table O) (ArithmeticTypingShiftSetup.out_aux sr) (normal_table O) ArithmeticNormalizedProgram.Wf [k;X]);
 [exact (ArithmeticTypedLiftSetup.source_output_normal_cover _ _ models)|exact (ArithmeticTypedLiftSetup.source_output_cover _ _ models)|exact (ArithmeticTypingShiftSetup.target_original _ _ msrc)|exact (original_model _ _ mo)|exact (ArithmeticTypingShiftSetup.target_auxiliary _ _ msrc)|exact (normal_model _ _ mo)|field (ArithmeticTypedSingleFrame.insertion _ _ _ _ _ _ _ _ _ _ mh input)]. Defined.
Definition target_wf:derives G (wf T n D).
Proof. eapply ArithmeticTypingContext.typing_context;[exact (normal_model _ _ mt)|exact (ArithmeticTypedSingleOperations.target_typing _ _ _ _ _ _ mh typeA)]. Defined.
Definition actual_env:derives G (ArithmeticJointEnvironment.environment O T T z one k X n D Z).
Proof. eapply (ArithmeticFusedSingleFields.environment _ H (ArithmeticTypingShiftSetup.context_bound sr) (ArithmeticTypingShiftSetup.context_table sr) one n D A u g i en);[exact mh|exact input|apply and_intro;[exact (ArithmeticTypingShiftSetup.context_original _ _ msrc)|exact (ArithmeticTypedSingleOperations.context _ _ _ _ _ _ mh typeA)]]. Defined.
Definition source_memory:derives G
 (ArithmeticRetainedLambdaMemory.entries O T (ArithmeticFusedFutureFrameEntries.target s)
 K z n D Zero k X Z).
Proof.
 eapply (ArithmeticFusedFuturePhysicalRoot.source_memory G O T T W maps a R0 Nc Rw Iw q k X n D Z z h);
 first [eassumption|reflexivity|exact source_wf|exact target_wf|exact actual_env].
Defined.
Definition initialize_for retained:derives G (And (ArithmeticFusedFutureFrameEntries.start s v)
 (And (ArithmeticFusedFutureFrameEntries.stored_for retained s v) (ArithmeticFusedFutureLiftedBudget.state K K w Zero n k Z))).
Proof.
 apply and_intro;[eapply (ArithmeticFusedFuturePhysicalRoot.start G O T T W maps a R0 Nc Rw Iw q k X n D Z z h);first [eassumption|exact source_wf|exact target_wf|exact actual_env]|].
 apply and_intro.
 - eapply (ArithmeticFusedFuturePhysicalRoot.storage_for retained G O T T W maps a R0 Nc Rw Iw q k X n D Z z h);try first [eassumption|exact source_wf|exact target_wf|exact actual_env].
   eapply ArithmeticFusedFutureSingleSource.covering;[exact mh|exact ms|exact typeA].
 - eapply (ArithmeticFusedFuturePhysicalRoot.profile G O T T W maps R0 Nc Rw Iw q k X n D Z z h);first [eassumption|exact source_wf|exact target_wf|exact actual_env].
Defined.
Definition initialize:=initialize_for false.
(** A single original substitution supplies both the retained storage and
    the older observer used when a variable returns a lambda. *)
Definition memory_root:derives G (And (ArithmeticFusedFutureFrameEntries.start s v)
 (And (ArithmeticFusedFutureFrameEntries.stored_for true s v)
 (And (ArithmeticFusedFutureLiftedBudget.state K K w Zero n k Z)
 (And (ArithmeticFusedFutureSourceMemory.memory T s v)
 (And (Le (ArithmeticOffsetIdentityBudget.reserve T) width)
 (Le (ArithmeticFusedZeroSelection.old T) width)))))).
Proof.
 pose proof (initialize_for true) as live.
 apply and_intro;[field live|apply and_intro;[field live|apply and_intro;[field live|]]].
 apply and_intro;[exact source_memory|apply and_intro].
 - apply ArithmeticFusedFuturePhysicalRoot.target_reserve.
 - apply ArithmeticFusedFuturePhysicalRoot.target_source_reserve.
Defined.
End Single.
End ArithmeticFusedFutureSingleRoot.
Print Assumptions ArithmeticFusedFutureSingleRoot.initialize.
Print Assumptions ArithmeticFusedFutureSingleRoot.memory_root.
Print Assumptions ArithmeticFusedFutureSingleRoot.source_memory.
