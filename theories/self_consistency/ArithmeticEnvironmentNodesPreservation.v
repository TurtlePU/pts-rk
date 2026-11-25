(** One bounded environment-code induction covers actual raw lookup and map; binder lifting preserves the maximum entry count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesBranches.
Module ArithmeticEnvironmentNodesPreservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.
Import ArithmeticEnvironmentNodesSyntax.ArithmeticEnvironmentNodesSyntax.
Import ArithmeticEnvironmentNodesBranches.ArithmeticEnvironmentNodesBranches.
Definition get_step G P E i v (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) (HL:derives G (listed P E))
 (HG:derives G (lookup P E i v)) : derives G (entry P v).
Proof.
 eapply ArithmeticRawReplacementProgram.cases;[|exact (raw_model G P HM)|exact HG].
 split;[eapply get_zero_branch;eassumption|split;[eapply get_successor_branch;eassumption|exact tt]].
Defined.
Definition map_step G P E F (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) (HL:derives G (listed P E))
 (HG:derives G (mapped P E F)) : derives G (listed P F).
Proof.
 eapply ArithmeticRawReplacementProgram.cases;[|exact (raw_model G P HM)|exact HG].
 split;[eapply shift_empty_branch;eassumption|split;[eapply shift_extension_branch;eassumption|exact tt]].
Defined.
Definition at_step G P E (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 apply and_intro.
 - pose proof (push 2 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   pose proof (push 2 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
   apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
   eapply get_step;[relax PM|relax PP|apply under,here|apply here].
 - pose proof (push 1 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   pose proof (push 1 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
   apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
   eapply map_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_preserved G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property P)) end;apply here.
Defined.
Definition get G P E i v (HM:derives G (conditions P))
 (HL:derives G (listed P E)) (HG:derives G (lookup P E i v)) : derives G (entry P v).
Proof.
 pose proof (all_elim G _ E (all_preserved G P HM)) as K;rewrite property_inst in K.
 exact (use_get G P E i v K HL HG).
Defined.
Definition map G P E F (HM:derives G (conditions P))
 (HL:derives G (listed P E)) (HG:derives G (mapped P E F)) : derives G (listed P F).
Proof.
 pose proof (all_elim G _ E (all_preserved G P HM)) as K;rewrite property_inst in K.
 exact (use_map G P E F K HL HG).
Defined.
Definition lift G P E F (HM:derives G (conditions P))
 (HL:derives G (listed P E)) (HG:derives G (mapped P E F))
 (HB:derives G (Le (binary GExtend F (unary TVar (nc 0))) (raw_bound P))) :
 derives G (listed P (binary GExtend F (unary TVar (nc 0)))).
Proof.
 eapply ArithmeticEnvironmentNodes.extend_entry;[exact (list_model G P HM)|exact (map G P E F HM HL HG)| |apply list_head;assumption].
 apply fresh_entry;[exact HM|eapply transitive;[apply forget_successor,second_bound|exact HB]].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 9
 (Imp (conditions (EnvironmentNodeParameters (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))
 (All (property (EnvironmentNodeParameters (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 9 apply all_intro;apply imp_intro;apply all_preserved;apply here. Defined.
End ArithmeticEnvironmentNodesPreservation.
Print Assumptions ArithmeticEnvironmentNodesPreservation.get.
Print Assumptions ArithmeticEnvironmentNodesPreservation.map.
Print Assumptions ArithmeticEnvironmentNodesPreservation.lift.
Print Assumptions ArithmeticEnvironmentNodesPreservation.universal.
