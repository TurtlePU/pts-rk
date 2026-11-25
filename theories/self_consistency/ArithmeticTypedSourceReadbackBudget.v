(** A fixed tower allowance for the destination tables of raw application
    and singleton-classifier readback. All four carriers and the two raw
    operands may grow together at the incoming stage. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationClosure ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax
 ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackCapacities ArithmeticTowerFixedIteration ArithmeticBoundedDigits ArithmeticTowerSyntax.
Module ArithmeticTypedSourceReadbackBudget.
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
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module C:=ArithmeticTypedSourceApplicationClosure.ArithmeticTypedSourceApplicationClosure.
Module E:=ArithmeticJointReadbackExport.ArithmeticJointReadbackExport.
Module J:=ArithmeticJointReadbackInitialSetup.ArithmeticJointReadbackInitialSetup.
Module U:=ArithmeticJointReadbackUniformApplication.ArithmeticJointReadbackUniformApplication.
Module T:=ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module X:=ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Module N:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Definition first P f u:=E.original (syntax_bound P) (normal_bound P) (worker_bound P) (U.seed (normal_bound P) f u).
Definition second P f u:=E.normal (syntax_bound P) (normal_bound P) (worker_bound P) (U.seed (normal_bound P) f u).
Definition resource P f u:=Add (Add (first P f u) (second P f u)) (Add (S.original P) (S.normal_target P)).
Definition settings B V M L:=HereditaryNormalParameters B V M L Zero Zero Zero Zero.
Definition budget B V M L f u:=resource (settings B V M L) f u.
Definition cost:=T.height (budget (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)).
Lemma first_original_subst B V M Q rho:subst_term rho (E.original B V M Q)=
 E.original (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q).
Proof. exact (f_equal X.syntax_bound (J.parameters_subst B V M Q Zero Zero Zero Zero Zero Zero Zero Zero Zero rho)). Qed.
Lemma first_normal_subst B V M Q rho:subst_term rho (E.normal B V M Q)=
 E.normal (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q).
Proof. exact (f_equal X.normal_bound (J.parameters_subst B V M Q Zero Zero Zero Zero Zero Zero Zero Zero Zero rho)). Qed.
Lemma budget_subst B V M L f u rho:subst_term rho (budget B V M L f u)=
 budget (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho L) (subst_term rho f) (subst_term rho u).
Proof. unfold budget,resource,first,second,S.original,S.normal_target,ArithmeticElementaryReadbackNaturality.original,ArithmeticElementaryReadbackNaturality.normal,
 ArithmeticElementaryReadbackNaturality.initial,ArithmeticElementaryReadbackNaturality.seed,S.grade,S.env,settings;
 cbn [syntax_bound normal_bound worker_bound entry_bound subst_term].
 rewrite !first_original_subst,!first_normal_subst,!ArithmeticJointReadbackReplacementInput.base_subst,!ArithmeticJointReadbackReplacementInput.seed_subst,
 !ArithmeticEnvironmentQuotationModels.read_size_subst,!ArithmeticEnvironmentQuotationModels.env_size_subst.
 unfold U.seed;cbn [subst_term];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition bound G P f u Z (B:derives G (Le (syntax_bound P) Z)) (V:derives G (Le (normal_bound P) Z))
 (M:derives G (Le (worker_bound P) Z)) (L:derives G (Le (entry_bound P) Z))
 (F:derives G (Le f Z)) (U0:derives G (Le u Z)):derives G (Le (resource P f u) (T.iterate cost Z)).
Proof.
 pose (sigma:=fun j=>match j with 0=>syntax_bound P|1=>normal_bound P|2=>worker_bound P|3=>entry_bound P|4=>f|_=>u end).
 assert (H:forall j,derives G (Le (sigma j) Z)) by (intros [|[|[|[|[|j]]]]];assumption).
 pose proof (T.expression_bound (budget (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)) G sigma Z H) as R.
 rewrite budget_subst in R;exact R.
Defined.
Definition from_bound G P Q f u Z (M:derives G (N.models Q))
 (HR:derives G (Le (resource P f u) Z)) (HO:derives G (Le Z (syntax_bound Q))) (HT:derives G (Le Z (normal_bound Q))):
 derives G (And (C.allowance P Q f u) (S.covers P Q)).
Proof.
 assert (O:derives G (Le (resource P f u) (syntax_bound Q))) by (eapply transitive;[exact HR|exact HO]).
 assert (V:derives G (Le (resource P f u) (normal_bound Q))) by (eapply transitive;[exact HR|exact HT]).
 apply and_intro.
 - apply and_intro;[exact M|apply and_intro].
   + eapply transitive;[|exact O]. unfold resource;eapply transitive;[apply extend_right|apply extend_right].
   + eapply transitive;[|exact V]. unfold resource;eapply transitive;[apply extend_left|apply extend_right].
 - apply and_intro;[apply and_intro;[exact M|apply and_intro]|apply and_intro].
   + eapply transitive;[|exact O]. unfold resource;eapply transitive;[apply extend_right|apply extend_left].
   + eapply transitive;[|exact V]. unfold resource;eapply transitive;[apply extend_left|apply extend_left].
   + eapply transitive;[|apply (J.original_cover G _ _ _ _ Zero Zero Zero Zero Zero Zero Zero Zero Zero)];apply extend_right.
   + apply extend_right.
Defined.
Theorem stage G P Q f u h M b t k Z Y (models:derives G (N.models Q))
 (SEG:derives G (ArithmeticTowerSyntax.segment h M b t)) (ROOM:derives G (Le (ArithmeticTowerFixedIteration.advance cost k) h))
 (START:derives G (ArithmeticBoundedDigits.digitF t b k Z))
 (END:derives G (ArithmeticBoundedDigits.digitF t b (ArithmeticTowerFixedIteration.advance cost k) Y))
 (B:derives G (Le (syntax_bound P) Z)) (V:derives G (Le (normal_bound P) Z)) (W:derives G (Le (worker_bound P) Z))
 (L:derives G (Le (entry_bound P) Z)) (F:derives G (Le f Z)) (U0:derives G (Le u Z))
 (BO:derives G (Le Y (syntax_bound Q))) (BA:derives G (Le Y (normal_bound Q))):
 derives G (And (C.allowance P Q f u) (S.covers P Q)).
Proof. eapply from_bound;[exact models| |exact BO|exact BA].
 eapply right_equality;[apply symmetry;exact (ArithmeticTowerFixedIteration.repeated cost G h M b t k Y Z SEG ROOM END START)|].
 exact (bound G P f u Z B V W L F U0). Qed.
End ArithmeticTypedSourceReadbackBudget.
Print Assumptions ArithmeticTypedSourceReadbackBudget.stage.
