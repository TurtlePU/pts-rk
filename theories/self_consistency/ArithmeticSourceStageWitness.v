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
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
Module ArithmeticSourceStageWitness.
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

Definition local_at k (v:nat->term):=Location k (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Definition witness (e:nat->term) k:=ArithmeticBoundedQuantifierBlocks.exists_block 6 (e 2)
 (funded (fun z=>up 6 (e z)) (local_at (up 6 k) Var)).
Definition substituted s x:=Location (subst_term s (index x)) (subst_term s (digit x)) (subst_term s (seed x))
 (subst_term s (raw x)) (subst_term s (normal x)) (subst_term s (worker x)) (subst_term s (entry x)).
Lemma fits_subst K xs s:subst_formula s (ArithmeticTypedSourceLeafPackets.fits K xs)=ArithmeticTypedSourceLeafPackets.fits (subst_term s K) (map (subst_term s) xs).
Proof. induction xs;[reflexivity|cbn [ArithmeticTypedSourceLeafPackets.fits map subst_formula];rewrite IHxs;reflexivity]. Qed.
Lemma funded_subst e a f:subst_formula f (funded e a)=funded (replaced f e) (substituted f a).
Proof. unfold funded,ends,observed,at_model;cbn [formulas subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,
 ArithmeticTypedLiftModelActions.normal_conditions_subst,ArithmeticTypedModelSyntax.instance_subst,fits_subst;reflexivity. Qed.
Lemma witness_rename e k f:rename_formula f (witness e k)=witness (acted f e) (rename_term f k).
Proof.
 unfold witness;rewrite block_rename,funded_rename;f_equal.
 erewrite ArithmeticSourceStageSelection.funded_ext;[|intro z;apply up_rename];unfold moved,local_at;cbn [index digit seed raw normal worker entry];rewrite up_rename;reflexivity.
Qed.
Definition values x (z:nat):=match z with 0=>entry x|1=>worker x|2=>normal x|3=>raw x|4=>seed x|_=>digit x end.
Definition install G e k x (IK:index x=k) (H:derives G (funded e x)):derives G (witness e k).
Proof.
 destruct x as [i d s r n u a];cbn in IK;subst k.
 assert (X:derives G (ArithmeticTypedSourceLeafPackets.fits (e 2) [i;d;s;r;n;u;a])).
 { exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ H)))))). }
 eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ (values (Location i d s r n u a))).
 - intros [|[|[|[|[|[|z]]]]]] L;try lia;unfold values;cbn [entry worker normal raw seed digit];
   first [exact (ArithmeticSourceBottomObservation.nth_bound _ _ _ X 1)|exact (ArithmeticSourceBottomObservation.nth_bound _ _ _ X 2)|exact (ArithmeticSourceBottomObservation.nth_bound _ _ _ X 3)|exact (ArithmeticSourceBottomObservation.nth_bound _ _ _ X 4)|exact (ArithmeticSourceBottomObservation.nth_bound _ _ _ X 5)|exact (ArithmeticSourceBottomObservation.nth_bound _ _ _ X 6)].
 - rewrite funded_subst;erewrite ArithmeticSourceStageSelection.funded_ext;[|intro z;apply assign_up].
   unfold substituted,local_at;cbn [index digit seed raw worker entry normal];rewrite assign_up;exact H.
Defined.
Definition select G e i k v (SG:derives G (supplied e)) (K:derives G (room e)) (I:derives G (Le i k)) (L:derives G (Le k (e 3)))
 (V:derives G (Le (e 0) v)) (D:derives G (at_digit e i v)):derives G (witness e k).
Proof.
 eapply (ArithmeticSourceStageSelection.choose G e i k v _ SG K I L V D);intros J f s m E F;rewrite witness_rename;exact (install J (acted f e) (rename_term f k) s E F).
Defined.
Definition open_at G e k B (H:derives G (witness e k))
 (C:forall J f s,ArithmeticSourceModelWitnesses.extends G J f->index s=rename_term f k->derives J (funded (acted f e) s)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise.
 apply (C _ (fun z=>6+z) (local_at (up 6 k) Var));[apply ArithmeticSourceModelWitnesses.under_block|reflexivity|apply here].
Defined.
End ArithmeticSourceStageWitness.
Print Assumptions ArithmeticSourceStageWitness.select.
Print Assumptions ArithmeticSourceStageWitness.open_at.
