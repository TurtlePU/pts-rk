From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
Module ArithmeticSourceStageSelection.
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
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Import ArithmeticClauseInvariant.ArithmeticClauseInvariant.

Import ArithmeticSourceLocations.ArithmeticSourceLocations.

Import ArithmeticSourceStageConstruction.ArithmeticSourceStageConstruction.
Definition digit_order G e i j x y (Sg:derives G (supplied e)) (I:derives G (Le i j)) (J:derives G (Le j (e 3)))
 (X:derives G (at_digit e i x)) (Y:derives G (at_digit e j y)):derives G (Le x y).
Proof. eapply ArithmeticWorkerBodyEnvironment.digit_order;[exact Sg|exact I|exact J|exact X|exact Y]. Defined.
Definition compose G J L f g (m:ArithmeticSourceModelWitnesses.extends G J f) (q:ArithmeticSourceModelWitnesses.extends J L g):ArithmeticSourceModelWitnesses.extends G L (fun z=>g (f z)).
Proof. intros B b;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply q,m,b. Defined.
Lemma funded_ext e a s (K:forall z,e z=a z):funded e s=funded a s.
Proof. unfold funded,ends,observed;repeat rewrite K;reflexivity. Qed.
Definition choose G e i k v B (SG:derives G (supplied e)) (K:derives G (room e)) (I:derives G (Le i k)) (L:derives G (Le k (e 3)))
 (V:derives G (Le (e 0) v)) (D:derives G (at_digit e i v))
 (C:forall J f s,ArithmeticSourceModelWitnesses.extends G J f->index s=rename_term f k->derives J (funded (acted f e) s)->derives J (rename_formula f B)):derives G B.
Proof.
 apply (ArithmeticSourceModelWitnesses.with_digit G (e 3) (e 4) (e 5) (e 6) k B SG L);intros J f x m XM XD.
 pose proof (m _ SG) as S1;rewrite supplied_rename in S1;pose proof (m _ K) as K1;rewrite room_rename in K1.
 pose proof (m _ D) as D1;rewrite at_digit_rename in D1.
 assert (WX:derives J (Le ((acted f e) 0) x)).
 { eapply transitive;[exact (m _ V)|];exact (digit_order J (acted f e) _ _ _ _ S1 (m _ I) (m _ L) D1 XD). }
 apply (in_model J (acted f e) (rename_term f k) x (rename_formula f B) S1 K1 (m _ L) WX XD).
 intros J2 g R N U A q F;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (C J2 (fun z=>g (f z)) (Location (rename_term g (rename_term f k)) (rename_term g x) (rename_term g x) R N U A)).
 - exact (compose G J J2 f g m q).
 - apply rename_term_comp.
 - erewrite <-funded_ext;[exact F|intro z;unfold acted;apply rename_term_comp].
Defined.
Definition between G e a b (Sg:derives G (supplied e)) (A:derives G (begins e a)) (B:derives G (ends e b)) (I:derives G (Le (index a) (index b))):
 derives G (ArithmeticTypedSourceTransfer.includes (at_model a) (at_model b)).
Proof.
 assert (FA:derives G (observed e a)) by (eapply and_left;exact A);assert (FB:derives G (observed e b)) by (eapply and_left;exact B).
 assert (E:derives G (Le (digit a) (digit b))). { eapply digit_order;[exact Sg|exact I| | |].
 all:repeat first [eapply and_left;exact FB|exact (and_left _ _ _ (and_right _ _ _ FA))|exact (and_left _ _ _ (and_right _ _ _ FB))]. }
 assert (W:derives G (Le (digit a) (seed b))) by (eapply transitive;[exact E|eapply and_right;exact B]).
 pose proof (and_right _ _ _ A) as X.
 apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact (conditions_at _ _ _ FA)|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact (conditions_at _ _ _ FB)|]].
 apply and_intro.
 - eapply transitive;[eapply and_left;eapply and_right;exact X|];eapply transitive;[exact W|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[eapply and_left;do 2 eapply and_right;exact X|];eapply transitive;[exact W|apply ArithmeticTypedModelSyntax.normal_cover].
Defined.
Definition early k G a : derives G (Le (index a) (index (raised k a))).
Proof. change (derives G (Le (index a) (ArithmeticTowerFixedIteration.advance k (index a))));eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition rows G e a (H:derives G (begins e a)):derives G (And (Le (e 0) (digit a)) (at_digit e (index a) (digit a))).
Proof. apply and_intro;[eapply and_left;eapply and_right;exact H|eapply and_left;eapply and_right;eapply and_left;exact H]. Defined.
End ArithmeticSourceStageSelection.
Print Assumptions ArithmeticSourceStageSelection.choose.
Print Assumptions ArithmeticSourceStageSelection.between.
