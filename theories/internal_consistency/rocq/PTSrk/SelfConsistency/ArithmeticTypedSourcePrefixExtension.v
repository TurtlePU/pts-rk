(** Every lookup in an extended source context has a complete typed classification in the corresponding extended normalized context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceProductGrade.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLambda ArithmeticNormalLookupValues ArithmeticNaturalHeadRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticReadbackScopeSyntax ArithmeticModelCarrier ArithmeticTypedSourcePrefix ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads ArithmeticTypingShiftWitnesses ArithmeticTypingShift ArithmeticTypingShiftTransport ArithmeticInsertionConstructors ArithmeticShiftOutputSyntax ArithmeticLookupConstructors ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceWeakening ArithmeticLookupViews ArithmeticScopeSerialization ArithmeticContextSerialization ArithmeticSerializationBounds.
Module ArithmeticTypedSourcePrefixExtension.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Import ArithmeticTypedSourcePrefix.ArithmeticTypedSourcePrefix.
Import ArithmeticTypedSourceWeakening.ArithmeticTypedSourceWeakening.
Definition frame W R F n D U:=And (model W R (Succ W)) (And (S.conditions F)
 (And (Le W (S.shift_bound F)) (And (insertion F n D (ext D U))
 (And (fact (S.out_original F) (Succ (S.out_bound F)) Code [D])
 (And (fact (S.out_original F) (Succ (S.out_bound F)) Code [U])
      (Le (invoke Lookup [ext D U;W;S.shift_bound F]) (S.out_bound F))))))).
Lemma frame_rename W R F n D U f : rename_formula f (frame W R F n D U)=frame (rename_term f W) (rename_term f R)
 (S.rename_parameters f F) (rename_term f n) (rename_term f D) (rename_term f U).
Proof. unfold frame,insertion,ext;cbn [rename_formula];rewrite model_rename,S.conditions_rename,ArithmeticContextInsertionSyntax.insertion_rename,
 !fact_rename,invoke_rename;cbn [map];rewrite !binary_rename;reflexivity. Qed.
Definition index_equal G P n D i k A (E:derives G (Eq k i)) (H:derives G (selected P n D k A)):
 derives G (selected P n D i A).
Proof.
 pose proof (eq_subst G k i (selected (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (Var 0) (shift_term A))) as J.
 unfold inst in J;rewrite !selected_subst,!parameters_inst,!instantiate_shift_term in J;exact (J E H).
Defined.
Definition branch G old W R F n D U i k A A' T d j g v
 (H:derives G (frame W R F n D U)) (BI:derives G (Le i W)) (E:derives G (Eq i (index old k)))
 (N:derives G (nat_value (source F) g v)) (B:derives G (body (source F) n D A (sort g) T d j))
 (SX:derives G (fact R (Succ W) Shift [Zero;A;A'])) (O:derives G (origin old F D U k T)):
 derives G (selected (target F) (Succ n) (ext D U) i A').
Proof.
 pose proof (and_left _ _ _ H) as MS;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as MF;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as BW;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as HI;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as CD;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as CU;pose proof (and_right _ _ _ H5) as QC.
 eapply index_equal;[apply symmetry;exact E|].
 eapply select_shifted;[exact MF|exact HI|exact N|exact B| |exact O|exact CD|exact CU|].
 - exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ Shift _ BW MS (S.shift_original _ _ MF) SX).
 - assert (BK:derives G (Le (index old k) W)) by (eapply left_equality;[exact E|exact BI]).
   eapply transitive;[|exact QC]. repeat first [apply reflexive|exact BK|apply pair_monotone].
Defined.
Definition old_entry G W R F n D U i k A A' (H:derives G (frame W R F n D U))
 (BI:derives G (Le i W)) (EI:derives G (Eq i (Succ k)))
 (SX:derives G (fact R (Succ W) Shift [Zero;A;A'])) (SEL:derives G (selected (source F) n D k A)):
 derives G (selected (target F) (Succ n) (ext D U) i A').
Proof.
 pose proof (push 5 (bound (source F)) G _ H) as PH;unfold raise in PH;rewrite frame_rename in PH;cbn [map rename_formula rename_term] in PH.
 pose proof (push 5 (bound (source F)) G _ BI) as PBI;unfold raise in PBI;cbn [map rename_formula rename_term] in PBI.
 pose proof (push 5 (bound (source F)) G _ EI) as PEI;unfold raise in PEI;cbn [map rename_formula rename_term] in PEI.
 pose proof (push 5 (bound (source F)) G _ SX) as PSX;unfold raise in PSX;rewrite fact_rename in PSX;cbn [map rename_formula rename_term] in PSX.

 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact SEL].
 unfold raise,ext;rewrite selected_rename,target_rename,binary_rename;cbn [rename_term].
 eapply (branch _ true);[relax PH|relax PBI|relax PEI|eapply and_left;eapply and_right;apply here|
 do 2 eapply and_right;apply here|relax PSX|eapply and_left;apply here].
Defined.
Definition input_entry G W R F n C D A U d j g v i Z (H:derives G (frame W R F n D U))
 (BI:derives G (Le i W)) (PF:derives G (prefix W R (source F) n C D))
 (N:derives G (nat_value (source F) g v)) (B:derives G (body (source F) n D A (sort g) U d j))
 (LK:derives G (fact R (Succ W) Lookup [ext C A;i;Z])):
 derives G (selected (target F) (Succ n) (ext D U) i Z).
Proof.
 pose proof (ArithmeticLookupViews.lookup_view _ _ _ _ _ _ _ (and_left _ _ _ H) LK) as VIEW.
 pose proof (push 2 W G _ H) as PH;unfold raise in PH;rewrite frame_rename in PH;cbn [map rename_formula rename_term] in PH.
 pose proof (push 2 W G _ BI) as PBI;unfold raise in PBI;cbn [map rename_formula rename_term] in PBI.
 pose proof (push 2 W G _ PF) as PPF;unfold raise in PPF;rewrite prefix_rename,source_rename in PPF;cbn [map rename_formula rename_term] in PPF.

 eapply or_elim;[exact VIEW| |].
 - eapply (branch _ false _ _ _ _ _ _ _ Zero);[apply under;exact H|apply under;exact BI|eapply and_left;apply here|
   apply under;exact N|apply under;exact B|eapply and_right;apply here|apply eq_reflexivity].
 - match goal with |-derives (?V::?G) _=>pose proof (ArithmeticBoundedQuantifierBlocks.context_inclusion 2 W G (V::G) (fun X XG=>or_intror XG)) as INC end.
   eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
   unfold raise,ext;rewrite selected_rename,target_rename,binary_rename;cbn [rename_term].
   eapply old_entry;[apply under;exact (weaken _ _ _ INC PH)|apply under;exact (weaken _ _ _ INC PBI)|
    eapply and_left;apply here|do 2 eapply and_right;apply here|].
   eapply select_at;[apply under;exact (weaken _ _ _ INC PPF)|eapply and_left;eapply and_right;apply here].
Defined.
Theorem extend G W R F n C D A U d j g v (MR:derives G (model W R (Succ W))) (MF:derives G (S.conditions F))
 (PF:derives G (prefix W R (source F) n C D)) (N:derives G (nat_value (source F) g v))
 (B:derives G (body (source F) n D A (sort g) U d j)) (BW:derives G (Le W (S.shift_bound F)))
 (BS:derives G (Le (ArithmeticSerializationBounds.limit (S.repl_bound F)) (S.out_bound F)))
 (QF:derives G (Le (query Wf [Succ n;ext D U]) (S.out_aux_bound F)))
 (QL:derives G (Le (invoke Lookup [ext D U;W;S.shift_bound F]) (S.out_bound F))):
 derives G (prefix W R (target F) (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (context_insertion _ _ _ _ _ _ _ _ _ _ MF N B QF) as WF.
 pose proof (normal_typed _ _ _ _ _ _ _ _ _ B) as TU.
 assert (H:derives G (frame W R F n D U)).
 { apply and_intro;[exact MR|apply and_intro;[exact MF|apply and_intro;[exact BW|]]].
   apply and_intro;[eapply and_left;exact WF|apply and_intro].
   - eapply ArithmeticContextSerialization.context_code;[exact (S.replacement_original _ _ MF)|exact (S.target_original _ _ MF)|exact BS|
     exact (ArithmeticTypingShiftCarrier.typed_context _ _ _ _ _ _ MF TU)].
   - apply and_intro;[|exact QL]. eapply ArithmeticScopeSerialization.scope_code;[exact (S.replacement_original _ _ MF)|exact (S.target_original _ _ MF)|exact BS|
     exact (ArithmeticTypingShiftCarrier.typed_subject _ _ _ _ _ _ MF TU)]. }
 apply and_intro;[eapply and_right;exact WF|].
 pose proof (push 2 W G _ H) as PH;unfold raise in PH;rewrite frame_rename in PH;cbn [map rename_formula rename_term] in PH.
 pose proof (push 2 W G _ PF) as PPF;unfold raise in PPF;rewrite prefix_rename,source_rename in PPF;cbn [map rename_formula rename_term] in PPF.
 pose proof (push 2 W G _ B) as PB;unfold raise in PB;rewrite body_rename,source_rename in PB;cbn [map rename_formula rename_term] in PB.
 pose proof (push 2 W G _ N) as PN;unfold raise in PN;cbn [map rename_formula rename_term] in PN.

 unfold nat_value in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
 unfold sort in PB;rewrite ArithmeticArgumentPruning.unary_rename in PB.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro. unfold maps,up,ext;cbn [rename_term];rewrite !binary_rename.
 unfold up_parameters;rewrite target_rename. eapply input_entry;[relax PH|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 W G 1 ltac:(lia))|relax PPF|relax PN|relax PB|apply here].
Qed.
End ArithmeticTypedSourcePrefixExtension.
Print Assumptions ArithmeticTypedSourcePrefixExtension.extend.
