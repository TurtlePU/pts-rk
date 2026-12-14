(** Recover equality of two raw endpoints from their actual common readback
    and the fully typed source packet of the first endpoint. Readback
    functionality identifies the packet's bounded witness internally. *)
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
Module ArithmeticTypedSourceEqualityReadback.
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






Module A:=ArithmeticTypedSourceApplicationReadback.ArithmeticTypedSourceApplicationReadback.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Definition at_point G P n D t u A0 v T d i a j g z h k w
 (M:derives G (conditions P)) (H:derives G (I.point P n D t A0 v T d i a j g z))
 (L:derives G (read P n t h w)) (R:derives G (read P n u k w)):derives G (E.equality P n D t u A0).
Proof.
 pose proof (I.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as X0.
 pose proof (ArithmeticTypedSourcePackets.unique G P n t h d w v M L (I.reading _ _ _ _ _ _ _ _ _ X0)) as EQ.
 pose (fields:=fun l=>nth l [z;g;j;a;i;d;T;v;k;i] Zero).
 eapply (E.pack G P n D t u A0 fields). apply and_intro;[exact H|].
 eapply I.read_at;[|exact (I.endpoint _ _ _ _ _ _ _ _ _ X0)].
 eapply ArithmeticFactTransport.transport;[|exact R]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]]].
Defined.
Definition at_scripts G P n D t u A0 v h k (M:derives G (conditions P)) (H:derives G (I.packet P n D t A0))
 (L:derives G (read P n t h v)) (R:derives G (read P n u k v)):derives G (E.equality P n D t u A0).
Proof.
 pose proof (push 8 (bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 8 (bound P) G _ L) as PL;unfold raise in PL;rewrite read_rename in PL.
 pose proof (push 8 (bound P) G _ R) as PR;unfold raise in PR;rewrite read_rename in PR.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H]. unfold raise;rewrite E.equality_rename.
 eapply at_point;[relax PM|apply here|relax PL|relax PR].
Defined.
Definition with_left G P n D t u A0 v h (M:derives G (conditions P)) (H:derives G (I.packet P n D t A0))
 (L:derives G (read P n t h v)) (R:derives G (A.readable P n u v)):derives G (E.equality P n D t u A0).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite I.packet_rename in PH.
 pose proof (renaming _ _ Datatypes.S L) as PL;rewrite read_rename in PL.
 eapply ex_elim;[exact R|]. unfold shift_formula;rewrite E.equality_rename.
 eapply at_scripts;[relax PM|relax PH|relax PL|eapply and_right;apply here].
Defined.
Theorem same_output G P n D t u A0 v (M:derives G (conditions P)) (H:derives G (I.packet P n D t A0))
 (L:derives G (A.readable P n t v)) (R:derives G (A.readable P n u v)):derives G (E.equality P n D t u A0).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite I.packet_rename in PH.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite A.readable_rename in PR.
 eapply ex_elim;[exact L|]. unfold shift_formula;rewrite E.equality_rename.
 eapply with_left;[relax PM|relax PH|eapply and_right;apply here|relax PR].
Qed.
End ArithmeticTypedSourceEqualityReadback.
Print Assumptions ArithmeticTypedSourceEqualityReadback.same_output.
