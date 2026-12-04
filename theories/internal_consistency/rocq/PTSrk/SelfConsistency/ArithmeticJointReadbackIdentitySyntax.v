(** Identity environments retain scope, exact entry counts and small-mass readbacks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassPositive ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticReadbackMassConstructors ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve
 ArithmeticWeakTargetCodeSetup ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticWeakTargetCodeEnvelope ArithmeticJointReadbackAtomic ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackUpdates ArithmeticEnvironmentNodesMonotone
 ArithmeticUniformRawTransfer ArithmeticReplacementCodeEnvelope ArithmeticReplacementCodeSyntax
 ArithmeticReplacementCodeReserves ArithmeticShiftNodesSyntax ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRaw ArithmeticUniformRawWeak
 ArithmeticUniformRawWeakSyntax ArithmeticCountedModelSyntax ArithmeticNumeralDeductions ArithmeticCertificateMassBinaryView.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExpansion ArithmeticTermNodesViews
 ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticRawExponentBudget ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackStructural ArithmeticJointReadbackReplacementExpansion.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticReadbackSupportShiftSetup ArithmeticReadbackSupportShift ArithmeticReadbackSupportLift ArithmeticEnvironmentMapScope ArithmeticReadbackConstructors.
Module ArithmeticJointReadbackIdentitySyntax.
Import ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Import ArithmeticJointReadbackRanges.ArithmeticJointReadbackRanges.

Import ArithmeticJointReadbackUpdates.ArithmeticJointReadbackUpdates.

Import ArithmeticJointReadbackRaw.ArithmeticJointReadbackRaw.

Import ArithmeticJointReadbackExpansion.ArithmeticJointReadbackExpansion.

Import ArithmeticJointReadbackStructural.ArithmeticJointReadbackStructural.

Import ArithmeticJointReadbackBinderResources.ArithmeticJointReadbackBinderResources.
Definition identity P n I:=ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.Identity [n;I].
Definition ready P l a:=And (Le (source_bound P) (context_limit P))
 (And (Le (source_bound P) (Exp (code_log P))) (And (Le (ArithmeticTreeCodes.numeral 8) l)
 (And (Le (Exp l) (mass_limit (mass_resource P))) (Le a (count_log P))))).
Definition bundle P l a n I:=And (scoped P n n I) (And (environment P n n I I l) (listed P a I)).
Definition point P l a n I:=Imp (identity P n I) (bundle P l a n I).
Definition at_length P l a n:=alls 1 (source_bound P)
 (point (up_parameters 1 P) (up 1 l) (up 1 a) (up 1 n) (Var 0)).
Definition property P l a:=at_length (rename_parameters Datatypes.S P) (shift_term l) (shift_term a) (Var 0).
Lemma identity_rename P n I rho : rename_formula rho (identity P n I)=
 identity (rename_parameters rho P) (rename_term rho n) (rename_term rho I).
Proof. unfold identity;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma identity_subst P n I rho : subst_formula rho (identity P n I)=
 identity (subst_parameters rho P) (subst_term rho n) (subst_term rho I).
Proof. unfold identity,ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma ready_rename P l a rho : rename_formula rho (ready P l a)=
 ready (rename_parameters rho P) (rename_term rho l) (rename_term rho a).
Proof. reflexivity. Qed.
Lemma ready_subst P l a rho : subst_formula rho (ready P l a)=
 ready (subst_parameters rho P) (subst_term rho l) (subst_term rho a).
Proof. reflexivity. Qed.
Lemma bundle_rename P l a n I rho : rename_formula rho (bundle P l a n I)=
 bundle (rename_parameters rho P) (rename_term rho l) (rename_term rho a) (rename_term rho n) (rename_term rho I).
Proof. unfold bundle;cbn [rename_formula];rewrite scoped_rename,environment_rename,listed_rename;reflexivity. Qed.
Lemma bundle_subst P l a n I rho : subst_formula rho (bundle P l a n I)=
 bundle (subst_parameters rho P) (subst_term rho l) (subst_term rho a) (subst_term rho n) (subst_term rho I).
Proof. unfold bundle;cbn [subst_formula];rewrite scoped_subst,environment_subst,listed_subst;reflexivity. Qed.
Lemma point_rename P l a n I rho : rename_formula rho (point P l a n I)=
 point (rename_parameters rho P) (rename_term rho l) (rename_term rho a) (rename_term rho n) (rename_term rho I).
Proof. unfold point;cbn [rename_formula];rewrite identity_rename,bundle_rename;reflexivity. Qed.
Lemma point_subst P l a n I rho : subst_formula rho (point P l a n I)=
 point (subst_parameters rho P) (subst_term rho l) (subst_term rho a) (subst_term rho n) (subst_term rho I).
Proof. unfold point;cbn [subst_formula];rewrite identity_subst,bundle_subst;reflexivity. Qed.
Lemma bundle_bounded P l a n I : bounded (bundle P l a n I).
Proof. apply bounded_and;[apply scoped_bounded|apply bounded_and;[apply environment_bounded|apply listed_bounded]]. Qed.
Lemma at_bounded P l a n : bounded (at_length P l a n).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticHereditaryFacts.fact_bounded|apply bundle_bounded]. Qed.
Lemma at_rename P l a n rho : rename_formula rho (at_length P l a n)=
 at_length (rename_parameters rho P) (rename_term rho l) (rename_term rho a) (rename_term rho n).
Proof. unfold at_length;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma at_subst P l a n rho : subst_formula rho (at_length P l a n)=
 at_length (subst_parameters rho P) (subst_term rho l) (subst_term rho a) (subst_term rho n).
Proof. unfold at_length;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst P l a n : inst n (property P l a)=at_length P l a n.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P l a rho : rename_formula (lift_rename rho) (property P l a)=
 property (rename_parameters rho P) (rename_term rho l) (rename_term rho a).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P l a : past (property P l a)=
 before (property (rename_parameters Datatypes.S P) (shift_term l) (shift_term a)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P l a n I (HP:derives G (at_length P l a n))
 (HI:derives G (identity P n I)) : derives G (bundle P l a n I).
Proof.
 pose (f:=fun _:nat=>I).
 assert (HB:forall i,i<1->derives G (Le (f i) (source_bound P))).
 { intros i H;unfold f;apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [n;I] 1 HI). }
 pose proof (assigned 1 G (source_bound P) _ f HB HP) as K.
 rewrite point_subst,parameters_assign,!assign_up in K;exact (imp_elim _ _ _ K HI).
Defined.
Definition prior G P l a n j (HP:derives G (before (property P l a) n))
 (HJ:derives G (Le (Succ j) n)) : derives G (at_length P l a j).
Proof. pose proof (use_row G _ n j HP HJ) as K;rewrite property_inst in K;exact K. Defined.
Definition bundle_context G P l a n I m (EQ:derives G (Eq n m)) (HB:derives G (bundle P l a n I)) : derives G (bundle P l a m I).
Proof.
 pose proof (eq_subst G n m (bundle (rename_parameters Datatypes.S P) (shift_term l) (shift_term a) (Var 0) (shift_term I))) as K.
 unfold inst in K;rewrite !bundle_subst,!parameters_inst,!instantiate_shift_term in K;exact (K EQ HB).
Defined.
Definition bundle_environment G P l a n I E (EQ:derives G (Eq I E)) (HB:derives G (bundle P l a n I)) : derives G (bundle P l a n E).
Proof.
 pose proof (eq_subst G I E (bundle (rename_parameters Datatypes.S P) (shift_term l) (shift_term a) (shift_term n) (Var 0))) as K.
 unfold inst in K;rewrite !bundle_subst,!parameters_inst,!instantiate_shift_term in K;exact (K EQ HB).
Defined.
End ArithmeticJointReadbackIdentitySyntax.
Print Assumptions ArithmeticJointReadbackIdentitySyntax.use_at.
