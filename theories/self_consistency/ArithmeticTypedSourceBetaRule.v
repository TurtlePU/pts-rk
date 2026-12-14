(** Source beta equality from the two real hereditary results. Both
    original substitutions and every endpoint readback are retained, and
    both normalized results are eliminated from the row's bounded output. *)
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
Module ArithmeticTypedSourceBetaRule.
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
Definition allowance_rename P Q t u f:rename_formula f (C.allowance P Q t u)=C.allowance (rename_parameters f P) (rename_parameters f Q) (rename_term f t) (rename_term f u).
Proof. unfold C.allowance;rewrite A.covering_rename,ArithmeticJointReadbackExport.original_rename,ArithmeticJointReadbackExport.normal_rename,ArithmeticJointReadbackUniformApplication.seed_rename;reflexivity. Qed.
Definition input P Q W O n (D:term) A0 U0 t T u arg d c a rawC C0 cc res s g z M:=
 And (conditions P) (And (conditions Q) (And (model W O (Succ W)) (And (Le W (syntax_bound P)) (And (fact O (Succ W) Substitute [Zero;u;rawC;s]) (And (fact O (Succ W) Substitute [Zero;u;t;res]) (And (nat_value P g z) (And (read P n A0 a U0) (And (read P (Succ n) t c T) (And (read P n u d arg) (And (read P (Succ n) rawC cc C0) (And (C.allowance P Q (lam A0 t) u) (And (S.covers P Q) (And (L.fits (syntax_bound P) (B.scope_heads n u arg rawC)) (And (L.fits (syntax_bound P) (B.scope_heads n u arg t)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) u arg)) (And (Le (B.limit n) (syntax_bound P)) (And (Le (B.limit n) (worker_bound P)) (And (Le (query ReadN [n;lam A0 t;lam_script a c;lam U0 T]) (normal_bound P)) (And (Le (ArithmeticPolynomialWorkerScope.capacity M) (syntax_bound Q)) (And (Le (ArithmeticFusedDomainQuotation.capacity M) (normal_bound Q)) (Le n M))))))))))))))))))))).
Lemma input_rename P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M f:rename_formula f (input P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M)=input (rename_parameters f P) (rename_parameters f Q) (rename_term f W) (rename_term f O) (rename_term f n) (rename_term f D) (rename_term f A0) (rename_term f U0) (rename_term f t) (rename_term f T) (rename_term f u) (rename_term f arg) (rename_term f d) (rename_term f c) (rename_term f a) (rename_term f rawC) (rename_term f C0) (rename_term f cc) (rename_term f res) (rename_term f s) (rename_term f g) (rename_term f z) (rename_term f M).
Proof. unfold input,nat_value,B.limit,lam,lam_script;cbn [rename_formula];
 rewrite !conditions_rename,model_rename,!fact_rename,!read_rename,allowance_rename,S.covers_rename,!ArithmeticTypedSourceLambda.fits_rename,!B.scope_heads_rename,B.heads_rename,!ArithmeticVariableListBounds.limit_rename,
 ArithmeticTypedSourceLambda.qt_rename,ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;
 cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Definition from_values G P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M r v T0 (H:derives G (input P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M))
 (BV:derives G (Le v M)) (BT:derives G (Le T0 M))
 (WORK:derives G (P0.value P r n D U0 T C0 arg g v T0)):
 derives G (E.equality Q n D (binary TApp (lam A0 t) u) res s).
Proof.
 pose proof (and_left _ _ _ H) as MP;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as MO;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as BW;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as OS;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as OB;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as NG;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as RA;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as RT;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as RU;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as RC;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as CA;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as CS;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as HS;pose proof (and_right _ _ _ H13) as H14.
 pose proof (and_left _ _ _ H14) as HB;pose proof (and_right _ _ _ H14) as H15.
 pose proof (and_left _ _ _ H15) as HH;pose proof (and_right _ _ _ H15) as H16.
 pose proof (and_left _ _ _ H16) as IO;pose proof (and_right _ _ _ H16) as H17.
 pose proof (and_left _ _ _ H17) as IW;pose proof (and_right _ _ _ H17) as H18.
 pose proof (and_left _ _ _ H18) as RH;pose proof (and_right _ _ _ H18) as H19.
 pose proof (and_left _ _ _ H19) as CS0;pose proof (and_right _ _ _ H19) as H20.
 pose proof (and_left _ _ _ H20) as CQ;pose proof (and_right _ _ _ H20) as BN.
 pose proof (and_left _ _ _ WORK) as H0;pose proof (and_right _ _ _ WORK) as ST.
 pose proof (and_left _ _ _ H0) as SB;pose proof (and_right _ _ _ H0) as V1.
 pose proof (and_left _ _ _ V1) as SF;pose proof (and_right _ _ _ V1) as V2.
 pose proof (and_left _ _ _ V2) as AP;pose proof (and_right _ _ _ V2) as V3.
 eapply (ArithmeticTypedSourceCompletedApplication.beta G P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s r r v T0 g z M);
 [exact MP|exact MQ|exact MO|exact BW|exact OS|exact OB|exact NG|exact RA|exact RT|exact RU|exact RC|exact CA|exact CS|exact HS|exact HB|exact HH|
 exact IO|exact IW|exact SB|exact SF|exact RH|apply reflects;eapply and_left;exact AP|eapply and_left;exact V3|eapply and_right;exact V3|exact ST|exact CS0|exact CQ|exact BN|exact BV|exact BT].
Defined.
Theorem beta G P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M r (H:derives G (input P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s g z M))
 (WORK:derives G (P0.result P M r n D U0 T C0 arg g)):
 derives G (E.equality Q n D (binary TApp (lam A0 t) u) res s).
Proof.
 pose proof (push 2 M G _ H) as PH;unfold raise in PH;rewrite input_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact WORK];unfold raise,lam;rewrite E.equality_rename,!binary_rename.
 eapply from_values;[relax PH|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 M G 1 ltac:(lia))|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 M G 0 ltac:(lia))|apply here].
Qed.
End ArithmeticTypedSourceBetaRule.
Print Assumptions ArithmeticTypedSourceBetaRule.beta.
