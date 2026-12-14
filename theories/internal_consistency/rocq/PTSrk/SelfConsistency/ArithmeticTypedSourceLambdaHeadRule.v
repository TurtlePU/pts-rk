(** Source typing and application congruence for any raw function whose
    image is a lambda, using one bounded typed-worker result for the body
    and codomain. The raw function can have reached the lambda by readback. *)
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
Module ArithmeticTypedSourceLambdaHeadRule.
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
Module C:=ArithmeticTypedSourceApplicationClosure.ArithmeticTypedSourceApplicationClosure.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module B:=ArithmeticTypedSourceSubstituteReadback.ArithmeticTypedSourceSubstituteReadback.
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module L:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Module R:=ArithmeticTypedSourceEqualityReadback.ArithmeticTypedSourceEqualityReadback.

Module N:=ArithmeticTypedSourceNormalizationClosure.ArithmeticTypedSourceNormalizationClosure.
Module K:=ArithmeticTypedSourceSortedWorker.ArithmeticTypedSourceSortedWorker.
Module F:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.

Module P0:=ArithmeticTypedSourcePairedWorker.ArithmeticTypedSourcePairedWorker.

Module X:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Definition input P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M:=
 And (conditions P) (And (conditions Q) (And (model W0 R0 (Succ W0)) (And (Le W0 (syntax_bound P)) (And (fact R0 (Succ W0) Substitute [Zero;u;cod;s]) (And (X.values P n D f u A cod (lam Ann body) x df fi du ui z U V m w a av b bv) (And (C.allowance P Q f u) (And (S.covers P Q) (And (L.fits (syntax_bound P) (B.scope_heads n u x cod)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) u x)) (And (Le (B.limit n) (syntax_bound P)) (And (Le (B.limit n) (worker_bound P)) (And (Le (ArithmeticPolynomialWorkerScope.capacity M) (syntax_bound Q)) (And (Le (ArithmeticFusedDomainQuotation.capacity M) (normal_bound Q)) (Le n M)))))))))))))).
Lemma input_rename P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M rho:rename_formula rho (input P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M)=input (rename_parameters rho P) (rename_parameters rho Q) (rename_term rho W0) (rename_term rho R0) (rename_term rho n) (rename_term rho D) (rename_term rho f) (rename_term rho u) (rename_term rho A) (rename_term rho cod) (rename_term rho Ann) (rename_term rho body) (rename_term rho x) (rename_term rho df) (rename_term rho fi) (rename_term rho du) (rename_term rho ui) (rename_term rho z) (rename_term rho U) (rename_term rho V) (rename_term rho m) (rename_term rho w) (rename_term rho a) (rename_term rho av) (rename_term rho b) (rename_term rho bv) (rename_term rho s) (rename_term rho M).
Proof. unfold input,lam,B.limit;cbn [rename_formula];rewrite !conditions_rename,model_rename,fact_rename,X.values_rename,
 ArithmeticTypedSourceBetaRule.allowance_rename,S.covers_rename,!ArithmeticTypedSourceLambda.fits_rename,B.scope_heads_rename,B.heads_rename,!ArithmeticVariableListBounds.limit_rename,
 ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename,binary_rename;reflexivity. Qed.
Definition from_values G P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M r v T0 (H0:derives G (input P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M))
 (WORK:derives G (P0.value P r n D Ann body V x b v T0)) (BV:derives G (Le v M)) (BT:derives G (Le T0 M)):
 derives G (I.packet Q n D (binary TApp f u) s).
Proof.
 pose proof (and_left _ _ _ H0) as MP;pose proof (and_right _ _ _ H0) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as MR;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as BM;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as OS;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as IH;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as CA;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as CS;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as HS;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as HH;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as IO;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as IW;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as BS;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as BQ;pose proof (and_right _ _ _ H13) as BN.

 pose proof (and_left _ _ _ WORK) as H;pose proof (and_right _ _ _ WORK) as ST.
 pose proof (and_right _ _ _ H) as J1;pose proof (and_left _ _ _ J1) as SF;pose proof (and_right _ _ _ J1) as J2.
 pose proof (and_left _ _ _ J2) as AP;pose proof (and_right _ _ _ J2) as J3.
 eapply (C.application G P Q W0 R0 n D f u A cod (lam Ann body) x df fi du ui z U V m w a av b bv s (Succ r) r v T0 M);
 [exact MP|exact MQ|exact MR|exact BM|exact OS|exact IH|exact CA|exact CS|exact HS|exact HH|exact IO|exact IW|
 exact AP|exact SF|eapply and_left;exact J3|eapply and_right;exact J3|exact ST|exact BS|exact BQ|exact BN|exact BV|exact BT].
Defined.
Theorem application G P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M r (H0:derives G (input P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M))
 (WORK:derives G (P0.result P M r n D Ann body V x b)):derives G (I.packet Q n D (binary TApp f u) s).
Proof.
 pose proof (push 2 M G _ H0) as PH;unfold raise in PH;rewrite input_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact WORK];unfold raise;rewrite I.packet_rename,binary_rename.
 eapply from_values;[relax PH|apply here|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 M G 1 ltac:(lia))|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 M G 0 ltac:(lia))].
Qed.
Definition eq_at G P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M r v T0 f2 u2 df2 du2 (H0:derives G (input P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M))
 (WORK:derives G (P0.value P r n D Ann body V x b v T0)) (BV:derives G (Le v M)) (BT:derives G (Le T0 M))
 (RF:derives G (read P n f2 df2 (lam Ann body))) (RU:derives G (read P n u2 du2 x)) (CR:derives G (C.allowance P Q f2 u2)):
 derives G (E.equality Q n D (binary TApp f u) (binary TApp f2 u2) s).
Proof.
 pose proof (from_values G P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M r v T0 H0 WORK BV BT) as LEFT.
 pose proof (and_left _ _ _ H0) as MP;pose proof (and_right _ _ _ H0) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as MR;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as BM;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as OS;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as IH;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as CA;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as CS;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as HS;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as HH;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as IO;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as IW;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as BS;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as BQ;pose proof (and_right _ _ _ H13) as BN.

 pose proof (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ WORK))) as W2;pose proof (and_left _ _ _ W2) as AP.
 pose proof (and_right _ _ _ (and_right _ _ _ IH)) as X2.
 pose proof (and_left _ _ _ X2) as HF;pose proof (and_left _ _ _ (and_right _ _ _ X2)) as HU.
 eapply (R.same_output G Q n D (binary TApp f u) (binary TApp f2 u2) s v);[exact MQ|exact LEFT| |].
 - eapply A.application;[exact MP|exact CA|exact (I.reading _ _ _ _ _ _ _ _ _ HF)|exact (I.reading _ _ _ _ _ _ _ _ _ HU)|exact AP].
 - eapply A.application;[exact MP|exact CR|exact RF|exact RU|exact AP].
Defined.
Theorem congruence G P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M r f2 u2 df2 du2 (H0:derives G (input P Q W0 R0 n D f u A cod Ann body x df fi du ui z U V m w a av b bv s M))
 (WORK:derives G (P0.result P M r n D Ann body V x b))
 (RF:derives G (read P n f2 df2 (lam Ann body))) (RU:derives G (read P n u2 du2 x)) (CR:derives G (C.allowance P Q f2 u2)):
 derives G (E.equality Q n D (binary TApp f u) (binary TApp f2 u2) s).
Proof.
 pose proof (push 2 M G _ H0) as PH;unfold raise in PH;rewrite input_rename in PH.
 pose proof (push 2 M G _ RF) as PF;unfold raise,lam in PF;rewrite read_rename,binary_rename in PF.
 pose proof (push 2 M G _ RU) as PU;unfold raise in PU;rewrite read_rename in PU.
 pose proof (push 2 M G _ CR) as PC;unfold raise in PC;rewrite ArithmeticTypedSourceBetaRule.allowance_rename in PC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact WORK];unfold raise;rewrite E.equality_rename,!binary_rename.
 eapply eq_at;[relax PH|apply here|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 M G 1 ltac:(lia))|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 M G 0 ltac:(lia))|relax PF|relax PU|relax PC].
Qed.
End ArithmeticTypedSourceLambdaHeadRule.
Print Assumptions ArithmeticTypedSourceLambdaHeadRule.application.
Print Assumptions ArithmeticTypedSourceLambdaHeadRule.congruence.
