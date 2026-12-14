(** Construct all eleven transport tables inside EA to extend a normalized prefix between supplied finite checker/typing model pairs. *)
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
Module ArithmeticTypedSourceContextExtension.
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
Import ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Definition setup W R P Q B:=And (model W R (Succ W)) (And (models P) (And (models Q)
 (And (Le W B) (And (Le (syntax_bound P) B) (And (Le (normal_bound P) B)
 (And (Le (L.output_limit B) (syntax_bound Q)) (Le (L.typing_limit B) (normal_bound Q)))))))).
Lemma setup_rename W R P Q B f : rename_formula f (setup W R P Q B)=
 setup (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_parameters f Q) (rename_term f B).
Proof. unfold setup;cbn [rename_formula];rewrite model_rename,!models_rename,L.output_limit_rename,L.typing_limit_rename;reflexivity. Qed.
Definition data W R P Q B n C D A U d j g v:=And (setup W R P Q B) (And (prefix W R P n C D)
 (And (nat_value P g v) (body P n D A (sort g) U d j))).
Lemma data_rename W R P Q B n C D A U d j g v f : rename_formula f (data W R P Q B n C D A U d j g v)=data
 (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_parameters f Q) (rename_term f B) (rename_term f n)
 (rename_term f C) (rename_term f D) (rename_term f A) (rename_term f U) (rename_term f d) (rename_term f j) (rename_term f g) (rename_term f v).
Proof. unfold data,nat_value,sort;cbn [rename_formula];rewrite setup_rename,prefix_rename,fact_rename,body_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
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
 eapply prefix_up;[exact OUT|]. eapply ArithmeticTypedSourcePrefixStage.extend;[exact MR|exact MF|
 exact (prefix_up _ _ _ _ _ _ _ _ IN PF)|exact (numeric _ _ _ Natural _ IN N)|exact (body_up _ _ _ _ _ _ _ _ _ _ IN HB)|exact BW].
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
Theorem extend G W R P Q B n C D A U d j g v (MR:derives G (model W R (Succ W)))
 (MP:derives G (models P)) (MQ:derives G (models Q))
 (BW:derives G (Le W B)) (BP:derives G (Le (syntax_bound P) B)) (BN:derives G (Le (normal_bound P) B))
 (BO:derives G (Le (L.output_limit B) (syntax_bound Q))) (BT:derives G (Le (L.typing_limit B) (normal_bound Q)))
 (PF:derives G (prefix W R P n C D)) (N:derives G (nat_value P g v)) (HB:derives G (body P n D A (sort g) U d j)):
 derives G (prefix W R Q (Succ n) (ext C A) (ext D U)).
Proof.
 eapply from_data;apply and_intro;[|apply and_intro;[exact PF|apply and_intro;[exact N|exact HB]]].
 apply and_intro;[exact MR|apply and_intro;[exact MP|apply and_intro;[exact MQ|]]].
 apply and_intro;[exact BW|apply and_intro;[exact BP|apply and_intro;[exact BN|apply and_intro;[exact BO|exact BT]]]].
Qed.
End ArithmeticTypedSourceContextExtension.
Print Assumptions ArithmeticTypedSourceContextExtension.extend.
