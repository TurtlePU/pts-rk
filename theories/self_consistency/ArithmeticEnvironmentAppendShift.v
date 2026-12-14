(** Complete source-code induction derives original EnvShift between appended environments from shifts of their parts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticStructuralCallBounds ArithmeticEnvironmentAppendShiftSyntax ArithmeticEnvironmentAppendView ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticHereditaryConstructors ArithmeticEnvironmentAppendShiftNodes.
Module ArithmeticEnvironmentAppendShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax.ArithmeticEnvironmentAppendSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Import ArithmeticEnvironmentAppendShiftSyntax.ArithmeticEnvironmentAppendShiftSyntax.
Import ArithmeticEnvironmentAppendShiftNodes.ArithmeticEnvironmentAppendShiftNodes.
Definition empty_branch G P I E F Q J H (HM:derives G (conditions P))
 (HLeft:derives G (envshift P E Q)) (HY:derives G (envshift P I J)) (HH:derives G (appended P Q J H)) :
 branch ArithmeticOffsetEnvironmentProgram.append_base G (append_bound P) (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P))
 (ArithmeticOffsetEnvironmentProgram.append_query E I F) (envshift P F H).
Proof.
 pose proof (push 1 (append_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (append_bound P) G _ HLeft) as PX;unfold raise in PX;rewrite envshift_rename in PX.
 pose proof (push 1 (append_bound P) G _ HY) as PY;unfold raise in PY;rewrite envshift_rename in PY.
 pose proof (push 1 (append_bound P) G _ HH) as PH;unfold raise in PH;rewrite appended_rename in PH.
 unfold branch,raise;rewrite envshift_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.append_base (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P)) Lookup
   [Var 0;atom GEmpty;Var 0] [E;I;F] 0 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.append_base (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P)) Lookup
   [Var 0;atom GEmpty;Var 0] [E;I;F] 1 eq_refl (here _ _)) as EI;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.append_base (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P)) Lookup
   [Var 0;atom GEmpty;Var 0] [E;I;F] 2 eq_refl (here _ _)) as EF end.
 cbn [nth] in EE,EI,EF.
 eapply transport;[|eapply (empty_value _ (up_parameters 1 P) (Var 0));[relax PM| | |relax PH]].
 - split;[exact EF|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|relax PX];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|relax PY];split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition extension_branch G P I E F Q J H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HP:derives G (before (property P) I)) (BF:derives G (Le F (append_bound P)))
 (HLeft:derives G (envshift P E Q)) (HY:derives G (envshift P I J)) (HH:derives G (appended P Q J H)) :
 branch ArithmeticOffsetEnvironmentProgram.append_step G (append_bound P) (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P))
 (ArithmeticOffsetEnvironmentProgram.append_query E I F) (envshift P F H).
Proof.
 pose proof (push 4 (append_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (append_bound P) G _ HLeft) as PX;unfold raise in PX;rewrite envshift_rename in PX.
 pose proof (push 4 (append_bound P) G _ HY) as PY;unfold raise in PY;rewrite envshift_rename in PY.
 pose proof (push 4 (append_bound P) G _ HH) as PH;unfold raise in PH;rewrite appended_rename in PH.
 pose proof (push 4 (append_bound P) G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
 pose proof (push 4 (append_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 (append_bound P) G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
 unfold branch,raise;rewrite envshift_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.append_step (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P)) Lookup
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [E;I;F] 0 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.append_step (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P)) Lookup
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [E;I;F] 1 eq_refl (here _ _)) as EI;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.append_step (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P)) Lookup
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [E;I;F] 2 eq_refl (here _ _)) as EF end.
 cbn [nth] in EE,EI,EF.
 eapply transport;[|eapply (node_value _ (up_parameters 4 P));[relax PM|relax PC| | | | | |relax PH]].
 - split;[exact EF|split;[apply eq_reflexivity|exact tt]].
 - eapply left_equality;[apply symmetry;exact EF|relax PF].
 - eapply prior_value;[relax PP|eapply right_equality;[exact EI|apply first_bound]].
 - match goal with |-derives ?C _=>exact (recursive_premise C ArithmeticOffsetEnvironmentProgram.append_step (external_table P) (external_capacity P) (append_table P) (Succ (append_bound P))
   (ArithmeticOffsetEnvironmentProgram.append_query E I F) 0 Lookup [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) end.
 - eapply transport;[|relax PX];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|relax PY];split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition point_step G P I E F Q J H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HP:derives G (before (property P) I)) (HF:derives G (appended P E I F)) (HLeft:derives G (envshift P E Q))
 (HY:derives G (envshift P I J)) (HH:derives G (appended P Q J H)) : derives G (envshift P F H).
Proof.
 eapply ArithmeticOffsetEnvironmentProgram.append_cases;[|exact (append_model G P HM)|exact HF].
 split;[exact (empty_branch G P I E F Q J H HM HLeft HY HH)|].
 split;[exact (extension_branch G P I E F Q J H HM HC HP (append_field G P E I F 2 HF) HLeft HY HH)|exact tt].
Defined.
Definition at_step G P I (HM:derives G (conditions P)) (HC:derives G (cover P)) (HP:derives G (before (property P) I)) : derives G (at_code P I).
Proof.
 pose proof (push 5 (append_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (append_bound P) G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
 pose proof (push 5 (append_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PC|relax PP|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_coherent G P (HM:derives G (conditions P)) (HC:derives G (cover P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite cover_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition through_shifts G P E I F Q J H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HF:derives G (appended P E I F)) (HLeft:derives G (envshift P E Q)) (HY:derives G (envshift P I J)) (HH:derives G (appended P Q J H)) : derives G (envshift P F H).
Proof. pose proof (all_elim G _ I (all_coherent G P HM HC)) as HP;rewrite property_inst in HP;exact (use_at G P I E F Q J H HP HF HLeft HY HH). Defined.
End ArithmeticEnvironmentAppendShift.
Print Assumptions ArithmeticEnvironmentAppendShift.all_coherent.
Print Assumptions ArithmeticEnvironmentAppendShift.through_shifts.
