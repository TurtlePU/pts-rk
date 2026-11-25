(** The actual extension case preserves both the entry mass and the
    paired tail invariant. Length, source and destination bounds are derived
    from the parent postcondition and literal constructor inequalities. *)
From Stdlib Require Import Lists.List Lia.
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
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftSetup.
Module ArithmeticReadbackSupportShiftValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticReadbackSupportShiftSetup.ArithmeticReadbackSupportShiftSetup.

Definition child_post G P n k E a F v b D x Q y
 (HO:derives G (post P n (Succ k) (binary GExtend E a) (binary GExtend F v) b
 (binary GExtend D x) (binary GExtend Q y))) : derives G (post P n k E F b D Q).
Proof.
 apply and_intro;[exact (post_context G P n _ _ _ _ _ _ HO)|].
 apply and_intro;[apply forget_successor;exact (post_length G P n _ _ _ _ _ _ HO)|].
 apply and_intro;[eapply transitive;[apply forget_successor,first_bound|exact (post_source_left G P n _ _ _ _ _ _ HO)]|].
 apply and_intro;[eapply transitive;[apply forget_successor,first_bound|exact (post_source_right G P n _ _ _ _ _ _ HO)]|].
 apply and_intro;[eapply transitive;[apply forget_successor,first_bound|exact (post_target_left G P n _ _ _ _ _ _ HO)]|].
 apply and_intro;[eapply transitive;[apply forget_successor,first_bound|exact (post_target_right G P n _ _ _ _ _ _ HO)]|].
 apply and_intro;[exact (post_budget G P n _ _ _ _ _ _ HO)|apply eq_reflexivity].
Defined.
Definition node G P k n E a F v D x Q y b
 (HM:derives G (conditions P)) (HP:derives G (at_length P k))
 (HE:derives G (source P n (Succ k) (binary GExtend E a) (binary GExtend F v) b))
 (HD:derives G (mapped P E D)) (HQ:derives G (mapped P F Q))
 (HA:derives G (shifted P a x)) (HV:derives G (shifted P v y))
 (HO:derives G (post P n (Succ k) (binary GExtend E a) (binary GExtend F v) b
 (binary GExtend D x) (binary GExtend Q y))) :
 derives G (target P (Succ n) (Succ k) (binary GExtend D x) (binary GExtend Q y) b).
Proof.
 pose proof (post_source_left G P n _ _ _ _ _ _ HO) as BE.
 pose proof (post_source_right G P n _ _ _ _ _ _ HO) as BF.
 pose proof (post_length G P n _ _ _ _ _ _ HO) as BK.
 pose proof (map_model G P HM) as MA.
 pose proof (lookup_capacity G P HM) as HC.
 assert (ET:derives G (source P n k E F b)).
 { exact (ArithmeticReadbackSupportProjection.tail G (mass_resource P) (mass_table P) (read_bound P) (read_table P)
 (map_bound P) (map_table P) (base_table P) (Succ (base_bound P)) (endpoint_bound P) n k E F a v b MA HC BE BF BK HE). }
 assert (EH:derives G (source_entry P n a v b)).
 { exact (ArithmeticReadbackSupportProjection.head G (mass_resource P) (mass_table P) (read_bound P) (read_table P)
 (map_bound P) (map_table P) (base_table P) (Succ (base_bound P)) (endpoint_bound P) n k E F a v b MA HC BE BF HE). }
 eapply ArithmeticReadbackSupportEnvironment.extension;[exact MA| |].
 - exact (use_at G P k n E F b D Q HP ET HD HQ (child_post G P n k E a F v b D x Q y HO)).
 - eapply (ArithmeticReadbackSupportEntry.shift G (mass_resource P) (mass_table P)
 (base_bound P) (base_table P) (read_bound P) (read_table P)
 (target_bound P) (target_table P) (output_bound P) (output_table P) (endpoint_bound P) n a v x y b).
   + exact (mass_model G P HM).
   + exact (original_model G P HM).
   + exact (read_model G P HM).
   + exact (target_model G P HM).
   + exact (output_model G P HM).
   + exact (original_capacity G P HM).
   + exact (read_capacity G P HM).
   + exact HA.
   + exact HV.
   + exact (post_context G P n _ _ _ _ _ _ HO).
   + eapply transitive;[apply forget_successor,second_bound|exact (post_target_left G P n _ _ _ _ _ _ HO)].
   + eapply transitive;[apply forget_successor,second_bound|exact (post_target_right G P n _ _ _ _ _ _ HO)].
   + exact (post_budget G P n _ _ _ _ _ _ HO).
   + exact EH.
Defined.
Definition zero_length G P n E F b : derives G (target P n Zero E F b).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply forward;[apply arithmetic,order_zero|apply under,under,here].
Defined.
Definition empty_left G P n k F b (HM:derives G (conditions P)) :
 derives G (target P n k (atom GEmpty) F b).
Proof. eapply ArithmeticReadbackSupportEnvironment.empty_left;exact (map_model G P HM). Defined.
Definition empty_right G P n k E b (HM:derives G (conditions P)) :
 derives G (target P n k E (atom GEmpty) b).
Proof. eapply ArithmeticReadbackSupportEnvironment.empty_right;exact (map_model G P HM). Defined.
End ArithmeticReadbackSupportShiftValues.
Print Assumptions ArithmeticReadbackSupportShiftValues.node.
