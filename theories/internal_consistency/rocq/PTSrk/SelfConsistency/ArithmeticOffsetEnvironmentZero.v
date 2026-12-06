(** Complete source-code induction shows every accepted zero-offset map equals its input environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds ArithmeticOffsetEnvironmentZeroSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftZero.
Module ArithmeticOffsetEnvironmentZero.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Import ArithmeticOffsetEnvironmentZeroSyntax.ArithmeticOffsetEnvironmentZeroSyntax.
Definition empty_branch G P E F :
 branch ArithmeticOffsetEnvironmentProgram.empty_rule G (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticOffsetEnvironmentProgram.query Zero E F) (Eq F E).
Proof.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.empty_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [Zero;E;F] 1 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.empty_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [Zero;E;F] 2 eq_refl (here _ _)) as EF end.
 eapply ArithmeticEquality.transitivity;[apply symmetry;exact EF|exact EE].
Defined.
Definition extension_branch G P E F (HM:derives G (conditions P)) (HP:derives G (before (property P) E)) :
 branch ArithmeticOffsetEnvironmentProgram.extension_rule G (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticOffsetEnvironmentProgram.query Zero E F) (Eq F E).
Proof.
 pose proof (push 5 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (map_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [Zero;E;F] 0 eq_refl (here _ _)) as ED;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [Zero;E;F] 1 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [Zero;E;F] 2 eq_refl (here _ _)) as EF;
  pose proof (recursive_premise C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
   (ArithmeticOffsetEnvironmentProgram.query Zero E F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HT;
  pose proof (external_premise C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
   (ArithmeticOffsetEnvironmentProgram.query Zero E F) 0 Shift [Zero;Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
 cbn [nth] in ED,EE,EF;cbn [up rename_term] in ED.
 eapply ArithmeticEquality.transitivity;[apply symmetry;exact EF|].
 eapply ArithmeticEquality.transitivity;[|exact EE].
 apply binary_equal.
 - eapply (use_at _ (up_parameters 5 P));[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact EE|apply first_bound]]|].
   eapply transport;[|exact HT];split;[exact ED|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - eapply (ArithmeticOffsetShiftZero.zero_identity _ (offset_parameters (up_parameters 5 P)) Zero (Var 3) (Var 4));[apply coherence;apply under;exact PM|].
   eapply transport;[|exact HS];split;[apply eq_reflexivity|split;[exact ED|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition point_step G P E F (HM:derives G (conditions P)) (HP:derives G (before (property P) E))
 (HF:derives G (mapped P Zero E F)) : derives G (Eq F E).
Proof. eapply ArithmeticOffsetEnvironmentProgram.cases;[|exact (mapping_model G P HM)|exact HF].
 split;[apply empty_branch|split;[exact (extension_branch G P E F HM HP)|exact tt]]. Defined.
Definition at_step G P E (HM:derives G (conditions P)) (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 1 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (map_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_zero G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition zero_identity G P E F (HM:derives G (conditions P)) (HF:derives G (mapped P Zero E F)) : derives G (Eq F E).
Proof. pose proof (all_elim G _ E (all_zero G P HM)) as HP;rewrite property_inst in HP;exact (use_at G P E F HP HF). Defined.
End ArithmeticOffsetEnvironmentZero.
Print Assumptions ArithmeticOffsetEnvironmentZero.all_zero.
Print Assumptions ArithmeticOffsetEnvironmentZero.zero_identity.
