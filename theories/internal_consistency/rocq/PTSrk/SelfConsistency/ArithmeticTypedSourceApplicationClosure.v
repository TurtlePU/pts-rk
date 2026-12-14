(** Close the original application typing rule once its typed hereditary
    calls succeed. The returned packet reads the raw application and the
    exact classifier selected by the original checker's substitution. *)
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
Module ArithmeticTypedSourceApplicationClosure.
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
Module B:=ArithmeticTypedSourceSubstituteReadback.ArithmeticTypedSourceSubstituteReadback.
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module K:=ArithmeticTypedSourceSortedWorker.ArithmeticTypedSourceSortedWorker.
Module T:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Module L:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module R:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Module E:=ArithmeticJointReadbackExport.ArithmeticJointReadbackExport.
Module U:=ArithmeticJointReadbackUniformApplication.ArithmeticJointReadbackUniformApplication.
Definition allowance P Q f u:=A.covering Q
 (E.original (syntax_bound P) (normal_bound P) (worker_bound P) (U.seed (normal_bound P) f u))
 (E.normal (syntax_bound P) (normal_bound P) (worker_bound P) (U.seed (normal_bound P) f u)).
Definition inclusion G P Q f u (M:derives G (conditions P)) (H:derives G (allowance P Q f u)):derives G (T.includes P Q).
Proof. pose (z:=U.seed (normal_bound P) f u). apply and_intro;[exact (T.joint _ _ M)|apply and_intro;[eapply and_left;exact H|]].
 apply and_intro;eapply transitive.
 - exact (ArithmeticJointReadbackInitialSetup.original_cover G (syntax_bound P) (normal_bound P) (worker_bound P) z Zero Zero Zero Zero Zero Zero Zero Zero Zero).
 - eapply and_left;eapply and_right;exact H.
 - exact (ArithmeticJointReadbackInitialSetup.normal_cover G (syntax_bound P) (normal_bound P) (worker_bound P) z Zero Zero Zero Zero Zero Zero Zero Zero Zero).
 - do 2 eapply and_right;exact H.
Defined.
Theorem application G P Q W O n D f u A C F arg df fi du ui z U0 V m s a av b bv res r q v T0 Z
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MO:derives G (model W O (Succ W))) (CW:derives G (Le W (syntax_bound P)))
 (orig:derives G (fact O (Succ W) Substitute [Zero;u;C;res]))
 (IH:derives G (R.values P n D f u A C F arg df fi du ui z U0 V m s a av b bv))
 (CA:derives G (allowance P Q f u)) (CC:derives G (S.covers P Q))
 (SC:derives G (L.fits (syntax_bound P) (B.scope_heads n u arg C)))
 (HH:derives G (L.fits (worker_bound P) (S.heads n (B.limit n) u arg)))
 (BO:derives G (Le (B.limit n) (syntax_bound P))) (BW:derives G (Le (B.limit n) (worker_bound P)))
 (AP:derives G (S.worker P J.Apply [r;n;F;arg;v])) (SU:derives G (S.worker P J.SubstituteForm [q;Zero;n;V;arg;T0]))
 (TY:derives G (typing P n D v T0)) (NV:derives G (normal P n v)) (CT:derives G (K.sorted P n D T0 b))
 (BS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity Z) (syntax_bound Q)))
 (BQ:derives G (Le (ArithmeticFusedDomainQuotation.capacity Z) (normal_bound Q)))
 (BN:derives G (Le n Z)) (BV:derives G (Le v Z)) (BT:derives G (Le T0 Z)):
 derives G (I.packet Q n D (binary TApp f u) res).
Proof.
 pose proof (and_right _ _ _ IH) as H1;pose proof (and_left _ _ _ H1) as RC;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as HF;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as HX;pose proof (and_right _ _ _ H3) as GR.
 pose proof (I.reading _ _ _ _ _ _ _ _ _ HF) as RF;pose proof (I.reading _ _ _ _ _ _ _ _ _ HX) as RX.
 pose proof (inclusion _ _ _ _ _ MP CA) as IN.
 eapply (ArithmeticTypedSourceNormalizationClosure.close G Q Z n D (binary TApp f u) res v T0 b bv);[exact MQ|exact BS|exact BQ|exact BN|exact BV|exact BT| | | | | | |].
 - exact (T.numeric _ _ _ Natural _ IN (and_left _ _ _ (and_right _ _ _ GR))).
 - eapply A.application;[exact MP|exact CA|exact RF|exact RX|exact AP].
 - eapply (B.classifier G P Q W O q n u C res arg du s V T0);[|exact BO|exact BW].
   apply and_intro;[exact MP|apply and_intro;[exact CC|apply and_intro;[exact MO|apply and_intro;[exact CW|]]]].
   apply and_intro;[exact orig|apply and_intro;[exact SC|apply and_intro;[exact HH|]]]. apply and_intro;[exact RX|apply and_intro;[exact RC|exact SU]].
 - exact (T.auxiliary _ _ _ Typing _ IN TY).
 - exact (T.auxiliary _ _ _ Normal _ IN NV).
 - exact (T.auxiliary _ _ _ Typing _ IN (and_left _ _ _ CT)).
 - exact (T.auxiliary _ _ _ Normal _ IN (and_right _ _ _ CT)).
Qed.
End ArithmeticTypedSourceApplicationClosure.
Print Assumptions ArithmeticTypedSourceApplicationClosure.application.
