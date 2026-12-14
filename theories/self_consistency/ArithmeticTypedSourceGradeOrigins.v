(** Where the selected operational grade is paid by the original source. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTypedSourceImageApplication.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationChildren ArithmeticTypedSourceHeadCases ArithmeticWorkerTransportNeutral.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases ArithmeticTypedSingleSetup.
From PTSrk.SelfConsistency Require Import ArithmeticNumericFiniteModel ArithmeticMaximumFunctionality.
Module ArithmeticTypedSourceGradeOrigins.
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
Definition code_field : forall xs k G, k<length xs->derives G (Le (Succ (nth k xs Zero)) (codes xs)).
Proof.
 induction xs as [|x xs IH];intros [|k] G L;cbn in L;try lia;cbn [codes nth].
 - apply ArithmeticPairDeductions.left_bound.
 - eapply transitive;[apply IH;lia|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition written G W R tag xs k v (M:derives G (model W R (Succ W))) (K:k<length xs)
 (N:derives G (fact R (Succ W) Natural [nth k xs Zero;v])):derives G (Le (Succ v) (pair_term tag (codes xs))).
Proof.
 eapply transitive;[apply successor_monotone;eapply ArithmeticNumericFiniteModel.natural_value_bound;
  [exact M|eapply and_left;exact N|eapply and_right;exact N]|].
 eapply transitive;[apply code_field;exact K|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition beta G W R z C A B t u a b av bv (M:derives G (model W R (Succ W)))
 (NA:derives G (fact R (Succ W) Natural [a;av])) (NB:derives G (fact R (Succ W) Natural [b;bv])) : derives G
 (And (Le (Succ av) (pair_term (nc 11) (codes [z;C;A;B;t;u;a;b]))) (Le (Succ bv) (pair_term (nc 11) (codes [z;C;A;B;t;u;a;b])))).
Proof. apply and_intro;[exact (written G W R (nc 11) [z;C;A;B;t;u;a;b] 6 av M ltac:(cbn;lia) NA)|exact (written G W R (nc 11) [z;C;A;B;t;u;a;b] 7 bv M ltac:(cbn;lia) NB)]. Defined.
Definition application G P p q w (M:derives G (conditions P)) (D:derives G (ArithmeticTypedSourceApplicationCases.data P p q w)):
 derives G (And (Le (Succ (w 15)) (w 7)) (Le (w 17) (w 7))).
Proof.
 pose proof (and_left _ _ _ D) as V;do 4 apply and_right in V.
 pose proof (ArithmeticMaximumFunctionality.maximum_view G (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))
  (Succ (w 15)) (w 17) (w 7) (original_model G P M) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ V)))) as R.
 apply and_intro;[eapply and_left;exact R|eapply and_left;eapply and_right;exact R].
Defined.
End ArithmeticTypedSourceGradeOrigins.
Print Assumptions ArithmeticTypedSourceGradeOrigins.beta.
Print Assumptions ArithmeticTypedSourceGradeOrigins.application.
