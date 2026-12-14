(** The four original beta premises select the body and its classifier in the same typed singleton. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticNormalizedInversion ArithmeticRelativeHornActions ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductRead ArithmeticTypingInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductTyping.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExport ArithmeticJointReadbackOutputPackage
 ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackInitialApplication ArithmeticJointReadbackResources
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackUniformApplication ArithmeticReadbackWitness
 ArithmeticRelativeModelCarrier ArithmeticTypedSourceTransfer ArithmeticHereditaryFacts ArithmeticHereditaryProgram.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceApplicationReadback ArithmeticRawReadbackPackage
 ArithmeticRawSingleModelSyntax ArithmeticRawSingleModels ArithmeticHereditaryCarrier ArithmeticJointReadbackReplacementInput
 ArithmeticJointReadbackUniformReplacement ArithmeticElementaryReadbackNaturality ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceClassifierReadback ArithmeticEnvironmentQuotationModels
 ArithmeticConstructedSingleReadback ArithmeticSingleReadbackOutput ArithmeticSingleReadbackInput ArithmeticNormalEnvironmentBounds
 ArithmeticHereditaryConstructors ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceSubstitutionExposure
 ArithmeticVariableListBounds ArithmeticElementaryIdentityModels ArithmeticIdentityModelSyntax ArithmeticIdentityEnvironmentSyntax
 ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticHereditaryCarrier
 ArithmeticTypedSourceLambda ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceNormalizationClosure
 ArithmeticTypedSourceSortedWorker ArithmeticTypedSourceImageApplication ArithmeticTypedSourceProductTyping
 ArithmeticTypedSourceImageBinders ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTypedSourceApplicationClosure.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceEqualityReadback ArithmeticTypedSourceSubstituteReadback ArithmeticHereditaryConstructors ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationEquality ArithmeticTypedSourceSortedWorker
 ArithmeticTypedSourceNormalizationClosure ArithmeticSourceEqualityPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCompletedApplication ArithmeticTypedSourcePairedWorker ArithmeticFusedWorkerStep.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBetaRule ArithmeticTypedSourceImageApplication.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceWorkerSelection
 ArithmeticTypedSourceLambdaHeadRule ArithmeticTypedSourceNeutralRule ArithmeticTypedSourceNeutralEquality
 ArithmeticTypedSingleSetup ArithmeticIdentityReplaceSetup ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep
 ArithmeticFusedDataEnvironment ArithmeticTypedSourceNeutralWorker ArithmeticWorkerTransportNeutral ArithmeticSubstitutionModelRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSuppliedApplication ArithmeticRigidReadback ArithmeticTypingContext ArithmeticTypedSingleOperations ArithmeticTypedLiftSetup ArithmeticFusedBetaReset.
Module ArithmeticTypedSourceBetaFrame.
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
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.







Definition readback_room P Q n A0 t u arg rawC a c U0 T M:=And (ArithmeticTypedSourceApplicationClosure.allowance P Q (lam A0 t) u) (And (ArithmeticTypedSourceSingletonReadback.covers P Q) (And (ArithmeticTypedSourceLeafPackets.fits (syntax_bound P) (ArithmeticTypedSourceSubstituteReadback.scope_heads n u arg rawC)) (And (ArithmeticTypedSourceLeafPackets.fits (syntax_bound P) (ArithmeticTypedSourceSubstituteReadback.scope_heads n u arg t)) (And (ArithmeticTypedSourceLeafPackets.fits (worker_bound P) (ArithmeticTypedSourceSingletonReadback.heads n (ArithmeticTypedSourceSubstituteReadback.limit n) u arg)) (And (Le (ArithmeticTypedSourceSubstituteReadback.limit n) (syntax_bound P)) (And (Le (ArithmeticTypedSourceSubstituteReadback.limit n) (worker_bound P)) (And (Le (query ReadN [n;lam A0 t;lam_script a c;lam U0 T]) (normal_bound P)) (And (Le (ArithmeticPolynomialWorkerScope.capacity M) (syntax_bound Q)) (And (Le (ArithmeticFusedDomainQuotation.capacity M) (normal_bound Q)) (Le n M)))))))))).
Definition at_sort G P n D t g w (M:derives G (conditions P))
 (H:derives G (ArithmeticSourceEqualityPackets.left_point P n D t (sort g) w)):derives G (ArithmeticTypedSourceImages.image P n D t (sort g) (w 7) (w 5) (w 4)).
Proof.
 pose proof (ArithmeticTypedSourceImages.classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as C0.
 pose proof (ArithmeticRigidReadback.leaf G false _ _ _ _ _ n g (w 3) (w 6) (normal_model _ _ M) (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ C0)) as R0.
 eapply ArithmeticTypedSourceImages.reclassify;[apply symmetry;exact R0|eapply ArithmeticTypedSourceImages.subject;exact H].
Defined.
Definition with_worker G H0 P Q W0 R0 n D A Cc t u a av b bv (wa wc wt wx:nat->term) s res J0 B0 M (Goal:formula)
 (BASE:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 R0 u Cc s))
 (SB:derives G (fact R0 (Succ W0) Substitute [Zero;u;t;res]))
 (NA:derives G (nat_value (ArithmeticTypedSingleSetup.source H0) a av)) (NB:derives G (nat_value (ArithmeticTypedSingleSetup.source H0) b bv))
 (HA:derives G (ArithmeticSourceEqualityPackets.left_point (ArithmeticTypedSingleSetup.source H0) n D A (sort a) wa))
 (HC:derives G (ArithmeticSourceEqualityPackets.left_point (ArithmeticTypedSingleSetup.source H0) (Succ n) (ext D (wa 7)) Cc (sort b) wc))
 (HT:derives G (ArithmeticSourceEqualityPackets.left_point (ArithmeticTypedSingleSetup.source H0) (Succ n) (ext D (wa 7)) t Cc wt))
 (HX:derives G (ArithmeticSourceEqualityPackets.left_point (ArithmeticTypedSingleSetup.source H0) n D u A wx))
 (B1:derives G (Le av (ArithmeticIdentityReplaceSetup.syntax_bound (ArithmeticTypedSingleSetup.identity H0))))
 (ROW:derives G (ArithmeticFusedWorkerRow.row (ArithmeticTypedSingleSetup.new_source H0) (ArithmeticTypedSingleSetup.target H0) J0 B0 av))
 (DB:derives G (ArithmeticFusedWorkerRow.data J0 (wt 7) (wc 7) (ArithmeticFusedDataEnvironment.limit n D (wa 7) (wx 7))))
 (DC:derives G (ArithmeticFusedWorkerRow.data J0 (wc 7) (sort b) (ArithmeticFusedDataEnvironment.limit n D (wa 7) (wx 7))))
 (RB:derives G (ArithmeticFusedWorkerStep.reset_room (ArithmeticTypedSingleSetup.target H0) B0 av n D (wt 7) (wc 7) (wx 7)))
 (RC:derives G (ArithmeticFusedWorkerStep.reset_room (ArithmeticTypedSingleSetup.target H0) B0 av n D (wc 7) (sort b) (wx 7)))
 (HQ:derives G (ArithmeticFusedWorkerStep.guards (ArithmeticTypedSingleSetup.target H0) B0 av n (wa 7) (wt 7) (wc 7) (wx 7)))
 (BM:derives G (Le B0 M))
 (ROOM:derives G (readback_room P Q n A t u (wx 7) Cc (wa 5) (wt 5) (wa 7) (wt 7) M))
 (F:derives G (ArithmeticTypedSourceBetaRule.input P Q W0 R0 n D A (wa 7) t (wt 7) u (wx 7) (wx 5) (wt 5) (wa 5) Cc (wc 7) (wc 5) res s b bv M)->derives G (ArithmeticTypedSourcePairedWorker.result P M av n D (wa 7) (wt 7) (wc 7) (wx 7) b)->derives G Goal):derives G Goal.
Proof.
 pose proof (and_left _ _ _ BASE) as MH;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as NP;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as IN;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as MQ;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as OR;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as WN;pose proof (and_right _ _ _ BASE) as SC.
 pose proof (and_left _ _ _ (and_right _ _ _ NP)) as MP.
 pose proof (ArithmeticTypedLiftSetup.source_model G (ArithmeticTypedSingleSetup.lift_setup H0) (ArithmeticTypedSingleSetup.models G H0 MH)) as MS.
 pose proof (ArithmeticTypedLiftSetup.new_target_model G (ArithmeticTypedSingleSetup.lift_setup H0) (ArithmeticTypedSingleSetup.models G H0 MH)) as MT.
 pose proof (at_sort G (ArithmeticTypedSingleSetup.source H0) n D A a wa MS HA) as IA.
 pose proof (at_sort G (ArithmeticTypedSingleSetup.source H0) (Succ n) (ext D (wa 7)) Cc b wc MS HC) as IC.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MS HT IC) as IT.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MS HX IA) as IX.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ IA) as TA;pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ IX) as TX.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ IT) as TT;pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ IC) as TC.
 assert (SD:derives G (ArithmeticTypedSourceWorkerSelection.seed H0 av n D (wa 7) (wc 7) (wx 7) b)).
 { apply and_intro;[eapply ArithmeticTypingContext.typing_context;[exact (normal_model _ _ MT)|
   exact (ArithmeticTypedSingleOperations.target_typing G H0 n D (wx 7) (wa 7) MH TX)]|].
   apply and_intro;[exact (ArithmeticFusedBetaReset.source_fact G H0 Typing [Succ n;ext D (wa 7);wc 7;sort b] MH TC)|].
   apply and_intro;[exact (ArithmeticFusedBetaReset.source_fact G H0 Normal [Succ n;wc 7] MH (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ IC))|].
   eapply ArithmeticFusedBetaReset.construct;[exact MH|exact TA|exact (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ IA)|exact TX|
    exact (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ IX)|exact NA|apply reflexive|exact B1]. }
 pose proof (ArithmeticTypedSourceWorkerSelection.paired_from_seed G H0 J0 B0 n D (wa 7) (wt 7) (wx 7) (wa 7) (wc 7) av b MH SD
 (ArithmeticFusedBetaReset.source_fact G H0 Typing [Succ n;ext D (wa 7);wt 7;wc 7] MH TT)
 (ArithmeticFusedBetaReset.source_fact G H0 Normal [Succ n;wt 7] MH (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ IT)) ROW DB DC RB RC HQ) as WORK.
 apply F.
 - apply and_intro;[exact MP|apply and_intro;[exact MQ|apply and_intro;[exact OR|apply and_intro;[exact WN|
   apply and_intro;[exact SC|apply and_intro;[exact SB|]]]]]].
   apply and_intro;[exact (ArithmeticTypedSourceWorkerTransfer.T.numeric _ _ _ Natural _ IN NB)|].
   apply and_intro;[exact (ArithmeticTypedSourceWorkerTransfer.T.auxiliary _ _ _ ReadN _ IN (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ IA))|].
   apply and_intro;[exact (ArithmeticTypedSourceWorkerTransfer.T.auxiliary _ _ _ ReadN _ IN (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ IT))|].
   apply and_intro;[exact (ArithmeticTypedSourceWorkerTransfer.T.auxiliary _ _ _ ReadN _ IN (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ IX))|].
   apply and_intro;[exact (ArithmeticTypedSourceWorkerTransfer.T.auxiliary _ _ _ ReadN _ IN (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ IC))|exact ROOM].
 - eapply ArithmeticTypedSourceWorkerTransfer.paired;[exact NP|exact BM|exact WORK].
Defined.
End ArithmeticTypedSourceBetaFrame.
Print Assumptions ArithmeticTypedSourceBetaFrame.with_worker.
