(** Full readback expansion recovers its hidden intermediate input.
    The exact output count is constructed, its scope follows from the proved
    code bound, and the tail receives both surviving reserves. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySyntax ArithmeticRawExponentBudget
 ArithmeticAdditionOrder ArithmeticReadbackCountReserve ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryResources ArithmeticWeakReadbackConstructors.
Module ArithmeticReadbackRecoveryExpansion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax.
Import ArithmeticReadbackRecoveryResources.ArithmeticReadbackRecoveryResources.
Definition tail_data G P c n t v s a e q u z
 (HI:derives G (data P true c n t v s a e))
 (HD:derives G (Le (Succ q) c))
 (HF:derives G (read P true n u q v))
 (SC:derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (HU:derives G (updated P q u a e s))
 (HZ:derives G (Le z (Exp (Add a a))))
 (HC:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) u z)) :
 derives G (data P true q n u v z (Add a a) (changed P e s)).
Proof.
 apply and_intro;[exact HF|apply and_intro;[exact HC|apply and_intro;[exact SC|]]].
 apply and_intro;[eapply transitive;[apply context_child;exact HD|exact (data_context G P true c n t v s a e HI)]|].
 apply and_intro;[exact HZ|].
 apply and_intro;[eapply and_left;eapply and_left;exact HU|].
 apply and_intro;[eapply and_left;eapply and_right;exact HU|].
 apply and_intro;[eapply and_right;eapply and_right;exact HU|].
 apply and_intro;[exact (data_output G P true c n t v s a e HI)|].
 eapply transitive;[apply forget_successor;exact HD|exact (data_certificate G P true c n t v s a e HI)].
Defined.
Definition tail G P b c n t v s a e q u
 (HP:derives G (before (property P) b))
 (HI:derives G (data P true c n t v s a e))
 (DX:derives G (Le (Succ q) b)) (HD:derives G (Le (Succ q) c))
 (HF:derives G (read P true n u q v))
 (SC:derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (HU:derives G (updated P q u a e s)) : derives G (result P true n u q v).
Proof.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite before_rename,property_rename in PP.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S DX) as PX;cbn [rename_formula rename_term] in PX.
 pose proof (renaming _ _ Datatypes.S HD) as PD;cbn [rename_formula rename_term] in PD.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite read_rename in PF.
 pose proof (renaming _ _ Datatypes.S SC) as PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite updated_rename in PU.
 eapply ex_elim;[exact (and_right _ _ _ (and_left _ _ _ HU))|].
 unfold shift_formula;rewrite result_rename.
 eapply prior;[relax PP|relax PX|].
 eapply tail_data;[relax PI|relax PD|relax PF|relax PS|relax PU|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition expand G P c n t v s a e d q u
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (EC:derives G (Eq (binary CConversion d q) c))
 (HI:derives G (data P true (binary CConversion d q) n t v s a e))
 (HW:derives G (ArithmeticWeakTargetModelRecovery.weak (source_normal_bound P) (source_normal P) n t d u))
 (HR:derives G (read P true n u q v)) : derives G (result P true n t (binary CConversion d q) v).
Proof.
 pose proof (ArithmeticBinaryConstructors.second_bound G CConversion d q) as DQ.
 pose proof (weak_update G P true _ n t v s a e d q u HM HI DQ HW) as HU.
 pose proof (context_bound G P true _ n t v s a e HI) as BN.
 pose proof (input_bound G P true _ n t v s a e HI) as BT.
 pose proof (data_output G P true _ n t v s a e HI) as BV.
 pose proof (data_certificate G P true _ n t v s a e HI) as BC.
 pose proof (updated_code G P q u a e s HU) as BU.
 assert (BD:derives G (Le d (certificate_limit P))) by
 (eapply transitive;[apply forget_successor,first_bound|exact BC]).
 pose proof (recover_weak G P n t d u HM HW BN BT BD BU) as WT.
 pose proof (updated_scope G P n t d u q a e s HM BN HW HU) as SU.
 assert (RT:derives G (result P true n u q v)).
 { eapply tail;[exact HP|exact HI|eapply right_equality;[exact EC|exact DQ]|exact DQ|exact HR|exact SU|exact HU]. }
 eapply ArithmeticWeakReadbackConstructors.expand;
 [exact (target_normal_model G P HM)|exact WT|exact RT|].
 exact (target_head G true P n t (binary CConversion d q) v HM BN BT BC BV).
Defined.
End ArithmeticReadbackRecoveryExpansion.
Print Assumptions ArithmeticReadbackRecoveryExpansion.tail.
Print Assumptions ArithmeticReadbackRecoveryExpansion.expand.
