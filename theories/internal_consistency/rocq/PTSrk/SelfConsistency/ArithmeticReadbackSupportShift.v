(** Complete bounded induction on environment length for the pointwise
    invariant with actual certificate masses. No transport law is assumed. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftValues.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftNodes.
Module ArithmeticReadbackSupportShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticReadbackSupportShiftSetup.ArithmeticReadbackSupportShiftSetup.
Definition at_zero G P : derives G (at_length P Zero).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 apply ArithmeticReadbackSupportShiftValues.zero_length.
Defined.
Definition at_successor G P k (HM:derives G (conditions P))
 (HP:derives G (at_length P k)) : derives G (at_length P (Succ k)).
Proof.
 pose proof (push 6 (range P) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (range P) G _ HP) as PP;unfold ArithmeticQuantifierBlocks.raise in PP;rewrite at_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply ArithmeticReadbackSupportShiftNodes.point_step;
 [relax PM|relax PP|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Lemma parameters_next P : subst_parameters next_subst (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S P.
Proof.
 unfold subst_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift.
Qed.
Definition all_shift G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;apply at_zero|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;unfold property;rewrite at_subst,parameters_next;cbn [subst_term next_subst].
 apply at_successor;[apply under;exact PM|apply here].
Defined.
Definition shift G P n k E F b D Q
 (HM:derives G (conditions P)) (HE:derives G (source P n k E F b))
 (HD:derives G (mapped P E D)) (HQ:derives G (mapped P F Q))
 (HO:derives G (post P n k E F b D Q)) : derives G (target P (Succ n) k D Q b).
Proof.
 pose proof (all_elim G _ k (all_shift G P HM)) as H;rewrite property_inst in H.
 exact (use_at G P k n E F b D Q H HE HD HQ HO).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 13 (Imp (conditions (SupportShiftParameters (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))) (All (property (SupportShiftParameters (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 13 apply all_intro;apply imp_intro,all_shift,here. Defined.
End ArithmeticReadbackSupportShift.
Print Assumptions ArithmeticReadbackSupportShift.shift.
Print Assumptions ArithmeticReadbackSupportShift.universal.
