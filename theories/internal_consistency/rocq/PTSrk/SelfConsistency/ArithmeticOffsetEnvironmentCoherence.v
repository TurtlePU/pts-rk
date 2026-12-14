(** Complete source-code induction constructs original EnvShift between adjacent pointwise offset maps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentView ArithmeticHereditaryConstructors ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence ArithmeticOffsetEnvironmentCoherenceNodes.
Module ArithmeticOffsetEnvironmentCoherence.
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
Import ArithmeticOffsetEnvironmentCoherenceSyntax.ArithmeticOffsetEnvironmentCoherenceSyntax.
Import ArithmeticOffsetEnvironmentCoherenceNodes.ArithmeticOffsetEnvironmentCoherenceNodes.
Definition empty_branch G P d E F H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HH:derives G (mapped P (Succ d) E H)) :
 branch ArithmeticOffsetEnvironmentProgram.empty_rule G (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticOffsetEnvironmentProgram.query d E F) (envshift P F H).
Proof.
 pose proof (push 1 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (map_bound P) G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
 pose proof (push 1 (map_bound P) G _ HH) as PH;unfold raise in PH;rewrite mapped_rename in PH.
 cbn [rename_term] in PH.
 unfold branch,raise;rewrite envshift_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.empty_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [d;E;F] 0 eq_refl (here _ _)) as ED;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.empty_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [d;E;F] 1 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.empty_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [d;E;F] 2 eq_refl (here _ _)) as EF end.
 cbn [nth] in ED,EE,EF.
 eapply transport;[|eapply (empty_value _ (up_parameters 1 P) (Var 0));[apply under;exact PM|apply under;exact PC|]].
 - split;[exact EF|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|apply under;exact PH].
   split;[apply successor,symmetry;exact ED|split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition extension_branch G P d E F H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HP:derives G (before (property P) E)) (BF:derives G (Le F (map_bound P)))
 (HH:derives G (mapped P (Succ d) E H)) :
 branch ArithmeticOffsetEnvironmentProgram.extension_rule G (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticOffsetEnvironmentProgram.query d E F) (envshift P F H).
Proof.
 pose proof (push 5 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (map_bound P) G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
 pose proof (push 5 (map_bound P) G _ HH) as PH;unfold raise in PH;rewrite mapped_rename in PH.
 pose proof (push 5 (map_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 (map_bound P) G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
 cbn [rename_term] in PH.
 unfold branch,raise;rewrite envshift_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [d;E;F] 0 eq_refl (here _ _)) as ED;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [d;E;F] 1 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [d;E;F] 2 eq_refl (here _ _)) as EF end.
 cbn [nth] in ED,EE,EF.
 eapply transport;[|eapply (node_value _ (up_parameters 5 P));[apply under;exact PM|apply under;exact PC| | | | |]].
 - split;[exact EF|split;[apply eq_reflexivity|exact tt]].
 - eapply left_equality;[apply symmetry;exact EF|apply under;exact PF].
 - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact EE|apply first_bound]].
 - match goal with |-derives ?C _=>exact (recursive_premise C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
   (ArithmeticOffsetEnvironmentProgram.query d E F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) end.
 - match goal with |-derives ?C _=>exact (external_premise C ArithmeticOffsetEnvironmentProgram.extension_rule (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ (map_bound P))
   (ArithmeticOffsetEnvironmentProgram.query d E F) 0 Shift [Zero;Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
 - eapply transport;[|apply under;exact PH].
   split;[apply successor,symmetry;exact ED|split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition point_step G P E d F H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HP:derives G (before (property P) E)) (HF:derives G (mapped P d E F)) (HH:derives G (mapped P (Succ d) E H)) : derives G (envshift P F H).
Proof.
 eapply ArithmeticOffsetEnvironmentProgram.cases;[|exact (mapping_model G P HM)|exact HF].
 split;[exact (empty_branch G P d E F H HM HC HH)|].
 split;[exact (extension_branch G P d E F H HM HC HP (map_field G P d E F 2 HF) HH)|exact tt].
Defined.
Definition at_step G P E (HM:derives G (conditions P)) (HC:derives G (cover P)) (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 3 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (map_bound P) G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
 pose proof (push 3 (map_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PC|relax PP|apply under,here|apply here].
Defined.
Definition all_coherent G P (HM:derives G (conditions P)) (HC:derives G (cover P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite cover_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition adjacent G P E d F H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HF:derives G (mapped P d E F)) (HH:derives G (mapped P (Succ d) E H)) : derives G (envshift P F H).
Proof. pose proof (all_elim G _ E (all_coherent G P HM HC)) as HP;rewrite property_inst in HP;exact (use_at G P E d F H HP HF HH). Defined.
End ArithmeticOffsetEnvironmentCoherence.
Print Assumptions ArithmeticOffsetEnvironmentCoherence.all_coherent.
Print Assumptions ArithmeticOffsetEnvironmentCoherence.adjacent.
