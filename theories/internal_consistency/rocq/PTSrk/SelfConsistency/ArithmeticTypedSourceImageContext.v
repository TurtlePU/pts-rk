(** The two output carriers for one binder fit 185 positions after the input in the same literal EA tower segment. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixExtension ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticInsertionScopeSteps ArithmeticLookupShiftCarrier ArithmeticSubstitutionTransportCarrier ArithmeticReadbackShiftCarrier ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTransfer ArithmeticTypedSourcePrefixStage.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextExtension ArithmeticTermTowerBounds ArithmeticTypingShiftModelHeights ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImagePrefix ArithmeticTypedSourceImages ArithmeticTypedSourceContextBudget.
Module ArithmeticTypedSourceImageContext.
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
Module L:=ArithmeticTypingShiftModelLimits.ArithmeticTypingShiftModelLimits.
Import ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.

Import ArithmeticTypedSourceImages.ArithmeticTypedSourceImages ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Import ArithmeticTypedSourcePrefixExtension.ArithmeticTypedSourcePrefixExtension.
Import ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Definition point_up G P Q n D t A u T d j e k g v (M:derives G (includes P Q))
 (H:derives G (point P n D t A u T d j e k g v)):derives G (point Q n D t A u T d j e k g v).
Proof. apply and_intro;[exact (numeric _ _ _ Natural _ M (and_left _ _ _ H))|apply and_intro];
 eapply image_up;[exact M|eapply subject;exact H|exact M|eapply classifier;exact H]. Defined.
Definition packet_up G P Q n D t A (M:derives G (includes P Q))
 (H:derives G (packet P n D t A)):derives G (packet Q n D t A).
Proof.
 pose proof (push 8 (bound P) G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite packet_rename.
 eapply pack;eapply point_up;[relax PM|apply here].
Defined.
Definition selected_up G P Q n D i A (M:derives G (includes P Q))
 (H:derives G (selected P n D i A)):derives G (selected Q n D i A).
Proof.
 pose proof (push 5 (bound P) G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite selected_rename.
 eapply ArithmeticTypedSourceImagePrefix.introduce.
 - eapply (numeric _ _ _ Lookup);[relax PM|eapply and_left;apply here].
 - eapply (numeric _ _ _ Natural);[relax PM|eapply and_left;eapply and_right;apply here].
 - eapply image_up;[relax PM|do 2 eapply and_right;apply here].
Defined.
Definition prefix_up G W R P Q n C D (M:derives G (includes P Q))
 (H:derives G (prefix W R P n C D)):derives G (prefix W R Q n C D).
Proof.
 apply and_intro;[exact (auxiliary _ _ _ Wf _ M (and_left _ _ _ H))|].
 pose proof (push 2 W G _ M) as PM;unfold raise in PM;rewrite includes_rename in PM.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 2 W G _ (and_right _ _ _ H)) as CF.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply selected_up;[relax PM|eapply imp_elim;[apply under;exact CF|apply here]].
Defined.
Definition sorted_body G F n D E A T A' T' d j g v (MF:derives G (S.conditions F))
 (INS:derives G (insertion F n D E)) (NA:derives G (nat_value (source F) g v))
 (B:derives G (image (source F) n D A (sort g) T d j))
 (SX:derives G (shift F A A')) (Y:derives G (shift F T T')):
 derives G (image (target F) (Succ n) E A' (sort g) T' d j).
Proof.
 eapply read_at.
 - eapply (ArithmeticTypingShiftTransport.readback_transport _ ArithmeticReadbackScopeSyntax.NormalRead);
   [exact MF|apply ArithmeticOrderDeductions.zero|exact (reading _ _ _ _ _ _ _ _ _ B)|exact SX|exact Y].
 - eapply ArithmeticTypedSourceWeakening.sorted_body;[exact MF|exact INS|exact NA|exact (endpoint _ _ _ _ _ _ _ _ _ B)|exact Y|exact Y].
Defined.
Definition select_shifted G old F n D U i A A' T d j g v (MF:derives G (S.conditions F))
 (I:derives G (insertion F n D (ext D U))) (N:derives G (nat_value (source F) g v))
 (B:derives G (image (source F) n D A (sort g) T d j)) (SX:derives G (shift F A A'))
 (O:derives G (origin old F D U i T))
 (CD:derives G (fact (S.out_original F) (Succ (S.out_bound F)) Code [D]))
 (CU:derives G (fact (S.out_original F) (Succ (S.out_bound F)) Code [U]))
 (Q:derives G (Le (invoke Lookup [ext D U;index old i;S.shift_bound F]) (S.out_bound F))):
 derives G (selected (target F) (Succ n) (ext D U) (index old i) A').
Proof.
 pose proof (ArithmeticTypingShiftCarrier.subject_shift G F n D T (sort g) Zero MF (ArithmeticOrderDeductions.zero _ _) (typed _ _ _ _ _ _ _ _ _ B)) as EY.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite S.conditions_rename in PMF;cbn [map rename_term] in PMF;try rewrite binary_rename,index_rename in PMF.
 pose proof (renaming _ _ Datatypes.S I) as PI;unfold insertion,ext in PI;rewrite ArithmeticContextInsertionSyntax.insertion_rename,binary_rename in PI;cbn [map rename_term] in PI;try rewrite binary_rename,index_rename in PI.
 pose proof (renaming _ _ Datatypes.S N) as PN;unfold nat_value in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN;try rewrite binary_rename,index_rename in PN.
 pose proof (renaming _ _ Datatypes.S B) as PB;unfold sort in PB;rewrite image_rename,source_rename,ArithmeticArgumentPruning.unary_rename in PB;cbn [map rename_term] in PB;try rewrite binary_rename,index_rename in PB.
 pose proof (renaming _ _ Datatypes.S SX) as PX;unfold shift in PX;rewrite fact_rename in PX;cbn [map rename_term] in PX;try rewrite binary_rename,index_rename in PX.
 pose proof (renaming _ _ Datatypes.S O) as PO;rewrite origin_rename in PO;cbn [map rename_term] in PO;try rewrite binary_rename,index_rename in PO.
 pose proof (renaming _ _ Datatypes.S CD) as PCD;rewrite fact_rename in PCD;cbn [map rename_term] in PCD;try rewrite binary_rename,index_rename in PCD.
 pose proof (renaming _ _ Datatypes.S CU) as PCU;rewrite fact_rename in PCU;cbn [map rename_term] in PCU;try rewrite binary_rename,index_rename in PCU.
 pose proof (renaming _ _ Datatypes.S Q) as PQ;unfold ext in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map rename_term] in PQ;try rewrite binary_rename,index_rename in PQ.

 eapply ex_elim;[exact EY|]. unfold shift_formula;rewrite selected_rename,target_rename,index_rename;unfold ext;rewrite binary_rename;cbn [rename_term].
 eapply (ArithmeticTypedSourceImagePrefix.introduce _ _ _ _ _ _ (Var 0) (shift_term d) (shift_term j) (shift_term g) (shift_term v)).
 - eapply destination_lookup;[relax PMF|relax PO|relax PCD|relax PCU|eapply and_right;eapply and_right;apply here|relax PQ].
 - eapply (ArithmeticTypingShiftCarrier.old_fact _ _ Natural);[relax PMF|relax PN].
 - eapply sorted_body;[relax PMF|relax PI|relax PN|relax PB|relax PX|eapply and_right;eapply and_right;apply here].
Defined.
Definition index_equal G P n D i k A (E:derives G (Eq k i)) (H:derives G (selected P n D k A)):
 derives G (selected P n D i A).
Proof.
 pose proof (eq_subst G k i (selected (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (Var 0) (shift_term A))) as J.
 unfold inst in J;rewrite !selected_subst,!parameters_inst,!instantiate_shift_term in J;exact (J E H).
Defined.
Definition branch G old W R F n D U i k A A' T d j g v
 (H:derives G (frame W R F n D U)) (BI:derives G (Le i W)) (E:derives G (Eq i (index old k)))
 (N:derives G (nat_value (source F) g v)) (B:derives G (image (source F) n D A (sort g) T d j))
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
 (N:derives G (nat_value (source F) g v)) (B:derives G (image (source F) n D A (sort g) U d j))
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
Theorem in_frame G W R F n C D A U d j g v (MR:derives G (model W R (Succ W))) (MF:derives G (S.conditions F))
 (PF:derives G (prefix W R (source F) n C D)) (N:derives G (nat_value (source F) g v))
 (B:derives G (image (source F) n D A (sort g) U d j)) (BW:derives G (Le W (S.shift_bound F)))
 (BS:derives G (Le (ArithmeticSerializationBounds.limit (S.repl_bound F)) (S.out_bound F)))
 (QF:derives G (Le (query Wf [Succ n;ext D U]) (S.out_aux_bound F)))
 (QL:derives G (Le (invoke Lookup [ext D U;W;S.shift_bound F]) (S.out_bound F))):
 derives G (prefix W R (target F) (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (context_insertion _ _ _ _ _ _ _ _ _ _ MF N (endpoint _ _ _ _ _ _ _ _ _ B) QF) as WF.
 pose proof (typed _ _ _ _ _ _ _ _ _ B) as TU.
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
 pose proof (push 2 W G _ B) as PB;unfold raise in PB;rewrite image_rename,source_rename in PB;cbn [map rename_formula rename_term] in PB.
 pose proof (push 2 W G _ N) as PN;unfold raise in PN;cbn [map rename_formula rename_term] in PN.

 unfold nat_value in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
 unfold sort in PB;rewrite ArithmeticArgumentPruning.unary_rename in PB.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro. unfold maps,up,ext;cbn [rename_term];rewrite !binary_rename.
 unfold up_parameters;rewrite target_rename. eapply input_entry;[relax PH|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 W G 1 ltac:(lia))|relax PPF|relax PN|relax PB|apply here].
Qed.
Theorem in_stage G W R F n C D A U d j g v (MR:derives G (model W R (Succ W))) (MF:derives G (S.conditions F))
 (PF:derives G (prefix W R (source F) n C D)) (N:derives G (nat_value (source F) g v))
 (B:derives G (image (source F) n D A (sort g) U d j)) (BW:derives G (Le W (S.src_bound F))):
 derives G (prefix W R (target F) (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (typed _ _ _ _ _ _ _ _ _ B) as TU.
 pose proof (ArithmeticTypingShiftCarrier.typed_context _ _ _ _ _ _ MF TU) as CD.
 pose proof (ArithmeticTypingShiftCarrier.typed_subject _ _ _ _ _ _ MF TU) as SU.
 pose proof (ArithmeticInsertionScopeSteps.successor_length _ _ _ _ _ CD) as BN.
 assert (BD:derives G (Le D (S.repl_bound F))) by (apply reflects;exact (field_bound _ _ _ _ _ 1 CD)).
 assert (BU:derives G (Le U (S.repl_bound F))) by (apply reflects;exact (field_bound _ _ _ _ _ 1 SU)).
 pose proof (ArithmeticContextInsertionBounds.base G (S.repl_bound F) D U BU) as BV.
 pose proof (ArithmeticContextInsertionCarrier.context_head G (S.repl_bound F) (Succ n) D (ext D U) BN BD BV) as HV.
 assert (BE:derives G (Le (ext D U) (S.context_bound F))).
 { eapply transitive;[exact (call_field G Context [Succ n;ext D U] 1)|].
   eapply transitive;[exact HV|exact (S.context_capacity _ _ MF)]. }
 assert (BS:derives G (Le W (S.shift_bound F))).
 { eapply transitive;[exact BW|exact (ArithmeticReadbackShiftCarrier.source_shift_bound _ _ (ArithmeticTypingShiftModels.readback_conditions _ _ MF))]. }
 eapply in_frame;[exact MR|exact MF|exact PF|exact N|exact B|exact BS| | |].
 - eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact (ArithmeticTypingShiftCarrier.replacement_shift_bound _ _ MF)|].
   eapply ArithmeticSubstitutionTransportCarrier.serialization_capacity;exact (ArithmeticTypingShiftModels.substitution_capacity _ _ MF).
 - eapply transitive;[|exact (ArithmeticTypingShiftModels.wf_capacity _ _ MF)].
   assert (BSN:derives G (Le (Succ n) (S.context_bound F))) by (eapply transitive;[exact BN|exact (ArithmeticTypingShiftCarrier.replacement_context_bound _ _ MF)]).
   repeat first [apply reflexive|exact BE|exact BSN|apply pair_monotone].
 - eapply transitive;[eapply ArithmeticLookupShiftCarrier.triple_bound;[exact BE|eapply transitive;[exact BS|exact (S.shift_context_capacity _ _ MF)]|exact (S.shift_context_capacity _ _ MF)]|].
   eapply transitive;[|exact (ArithmeticTypingShiftModels.lookup_target_capacity _ _ MF)].
   eapply transitive;[apply extend_right|apply extend_left].
Qed.
Import ArithmeticTypedSourceContextExtension.ArithmeticTypedSourceContextExtension.
Definition data W R P Q B n C D A U d j g v:=And (setup W R P Q B) (And (prefix W R P n C D)
 (And (nat_value P g v) (image P n D A (sort g) U d j))).
Lemma data_rename W R P Q B n C D A U d j g v f : rename_formula f (data W R P Q B n C D A U d j g v)=data
 (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_parameters f Q) (rename_term f B) (rename_term f n)
 (rename_term f C) (rename_term f D) (rename_term f A) (rename_term f U) (rename_term f d) (rename_term f j) (rename_term f g) (rename_term f v).
Proof. unfold data,nat_value,sort;cbn [rename_formula];rewrite setup_rename,prefix_rename,fact_rename,image_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition after_tables G W R P Q B n C D A U d j g v O T s p l h c o a f i
 (H:derives G (data W R P Q B n C D A U d j g v))
 (MF:derives G (S.conditions (L.instance B O T s p l h c o a f i))):
 derives G (prefix W R Q (Succ n) (ext C A) (ext D U)).
Proof.
 pose (F:=L.instance B O T s p l h c o a f i).
 pose proof (and_left _ _ _ H) as K. pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as PF;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as N;pose proof (and_right _ _ _ H2) as HB.
 pose proof (and_left _ _ _ K) as MR;pose proof (and_right _ _ _ K) as K1.
 pose proof (and_left _ _ _ K1) as MP;pose proof (and_right _ _ _ K1) as K2.
 pose proof (and_left _ _ _ K2) as MQ;pose proof (and_right _ _ _ K2) as K3.
 pose proof (and_left _ _ _ K3) as BW;pose proof (and_right _ _ _ K3) as K4.
 pose proof (and_left _ _ _ K4) as BP;pose proof (and_right _ _ _ K4) as K5.
 pose proof (and_left _ _ _ K5) as BN;pose proof (and_right _ _ _ K5) as K6.
 assert (IN:derives G (includes P (source F))).
 { apply and_intro;[exact MP|apply and_intro;[apply and_intro;[exact (S.source_original _ _ MF)|exact (S.source_auxiliary _ _ MF)]|apply and_intro;[exact BP|exact BN]]]. }
 assert (OUT:derives G (includes (target F) Q)).
 { apply and_intro;[apply and_intro;[exact (S.target_original _ _ MF)|exact (S.target_auxiliary _ _ MF)]|apply and_intro;[exact MQ|exact K6]]. }
 eapply prefix_up;[exact OUT|]. eapply in_stage;[exact MR|exact MF|
 exact (prefix_up _ _ _ _ _ _ _ _ IN PF)|exact (numeric _ _ _ Natural _ IN N)|exact (image_up _ _ _ _ _ _ _ _ _ _ IN HB)|exact BW].
Defined.
Definition after_sources G W R P Q B n C D A U d j g v O T
 (H:derives G (data W R P Q B n C D A U d j g v)) (F:derives G (ArithmeticTypingShiftModelSyntax.package B O T)):
 derives G (prefix W R Q (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (push 9 (ArithmeticFiniteSetActions.capacity (Succ (L.model_limit B))) G _ H) as PH;unfold raise in PH;rewrite data_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact F].
 unfold raise,ext;rewrite prefix_rename,!binary_rename;cbn [rename_term].
 eapply after_tables;[relax PH|apply here].
Defined.
Theorem from_data G W R P Q B n C D A U d j g v (H:derives G (data W R P Q B n C D A U d j g v)):
 derives G (prefix W R Q (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (push 2 (ArithmeticTypingShiftAllModels.storage B) G _ H) as PH;unfold raise in PH;rewrite data_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypingShiftAllModels.construct G B)].
 unfold raise,ext;rewrite prefix_rename,!binary_rename;cbn [rename_term].
 eapply after_sources;[relax PH|apply here].
Qed.
Theorem across_models G W R P Q B n C D A U d j g v (MR:derives G (model W R (Succ W)))
 (MP:derives G (models P)) (MQ:derives G (models Q))
 (BW:derives G (Le W B)) (BP:derives G (Le (syntax_bound P) B)) (BN:derives G (Le (normal_bound P) B))
 (BO:derives G (Le (L.output_limit B) (syntax_bound Q))) (BT:derives G (Le (L.typing_limit B) (normal_bound Q)))
 (PF:derives G (prefix W R P n C D)) (N:derives G (nat_value P g v)) (HB:derives G (image P n D A (sort g) U d j)):
 derives G (prefix W R Q (Succ n) (ext C A) (ext D U)).
Proof.
 eapply from_data;apply and_intro;[|apply and_intro;[exact PF|apply and_intro;[exact N|exact HB]]].
 apply and_intro;[exact MR|apply and_intro;[exact MP|apply and_intro;[exact MQ|]]].
 apply and_intro;[exact BW|apply and_intro;[exact BP|apply and_intro;[exact BN|apply and_intro;[exact BO|exact BT]]]].
Qed.
Theorem extend G W R P Q h M b t k B Z n C D A U d j g v
 (MR:derives G (model W R (Succ W))) (MP:derives G (models P)) (MQ:derives G (models Q))
 (SEG:derives G (ArithmeticTowerSyntax.segment h M b t))
 (STEP:derives G (Le (ArithmeticTowerFixedIteration.advance 185 k) h))
 (START:derives G (ArithmeticBoundedDigits.digitF t b k B))
 (END:derives G (ArithmeticBoundedDigits.digitF t b (ArithmeticTowerFixedIteration.advance 185 k) Z))
 (BW:derives G (Le W B)) (BP:derives G (Le (syntax_bound P) B)) (BN:derives G (Le (normal_bound P) B))
 (BO:derives G (Le Z (syntax_bound Q))) (BT:derives G (Le Z (normal_bound Q)))
 (PF:derives G (prefix W R P n C D)) (N:derives G (nat_value P g v)) (HB:derives G (image P n D A (sort g) U d j)):
 derives G (prefix W R Q (Succ n) (ext C A) (ext D U)).
Proof.
 pose proof (ArithmeticTowerFixedIteration.repeated 185 G h M b t k Z B SEG STEP END START) as E.
 pose proof (ArithmeticTypedSourceContextBudget.costs G B) as H.
 eapply across_models;[exact MR|exact MP|exact MQ|exact BW|exact BP|exact BN| | |exact PF|exact N|exact HB].
 - eapply transitive;[eapply right_equality;[apply symmetry;exact E|eapply and_left;exact H]|exact BO].
 - eapply transitive;[eapply right_equality;[apply symmetry;exact E|eapply and_right;exact H]|exact BT].
Qed.
End ArithmeticTypedSourceImageContext.
Print Assumptions ArithmeticTypedSourceImageContext.extend.
Print Assumptions ArithmeticTypedSourceImageContext.packet_up.
