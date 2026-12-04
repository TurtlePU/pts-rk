(** Both literal alignment clauses construct the required lookup branches.
    Their actual fields determine the destination and the source index change. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticMappedLookup ArithmeticEnvironmentInsertionBounds ArithmeticEnvironmentLookupViews ArithmeticAlignedLookupSyntax ArithmeticEnvironmentAlignmentProgram ArithmeticAlignedLookupValues.
Module ArithmeticAlignedLookupCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction.ArithmeticMappedLookupConstruction ArithmeticAlignedLookupSyntax.ArithmeticAlignedLookupSyntax ArithmeticAlignedLookupValues.ArithmeticAlignedLookupValues.
Definition base_branch G P Y U k j E F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (HG:derives G (get P E i u)) :
 branch ArithmeticEnvironmentAlignmentProgram.base_rule G (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticEnvironmentAlignmentProgram.query j k E F) (result P Y U k j F i u).
Proof.
 pose proof (push 4 (map_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (map_bound P) G _ MT) as PMT;unfold raise in PMT;rewrite output_model_rename in PMT.
 pose proof (push 4 (map_bound P) G _ CY) as PCY;unfold raise in PCY;cbn [rename_formula] in PCY.
 pose proof (push 4 (map_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 4 (map_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite get_rename in PHG.
 rewrite limit_rename in PCY.
 unfold branch,raise;rewrite result_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.base_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 3)] [j;k;E;F] 0 eq_refl (here _ _)) as EJ;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.base_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 3)] [j;k;E;F] 1 eq_refl (here _ _)) as EK;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.base_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 3)] [j;k;E;F] 2 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.base_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 3)] [j;k;E;F] 3 eq_refl (here _ _)) as EF end.
 cbn [nth] in EJ,EK,EE,EF.
 eapply cutoff_equal;[exact EJ|];eapply environment_equal;[exact EF|].
 eapply (base_value _ (up_parameters 4 P));[apply under;exact PHM|apply under;exact PMT|apply under;exact PCY| | |].
 - eapply left_equality;[apply symmetry;exact EF|apply under;exact PBF].
 - match goal with |-derives ?C _=>pose proof (recursive_premise C ArithmeticEnvironmentAlignmentProgram.base_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
    (ArithmeticEnvironmentAlignmentProgram.query j k E F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HI end.
   eapply transport;[|exact HI];split;[exact EK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - eapply transport;[|apply under;exact PHG];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition zero_branch G P Y U k j E F u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (HG:derives G (get P E Zero u)) :
 branch ArithmeticEnvironmentAlignmentProgram.step_rule G (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticEnvironmentAlignmentProgram.query j k E F) (result P Y U k j F Zero u).
Proof.
 pose proof (push 6 (map_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 6 (map_bound P) G _ MT) as PMT;unfold raise in PMT;rewrite output_model_rename in PMT.
 pose proof (push 6 (map_bound P) G _ CY) as PCY;unfold raise in PCY;cbn [rename_formula] in PCY.
 pose proof (push 6 (map_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 6 (map_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite get_rename in PHG.
 rewrite limit_rename in PCY.
 unfold branch,raise;rewrite result_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 0 eq_refl (here _ _)) as EJ;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 1 eq_refl (here _ _)) as EK;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 2 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 3 eq_refl (here _ _)) as EF end.
 cbn [nth] in EJ,EK,EE,EF.
 eapply cutoff_equal;[exact EJ|];eapply environment_equal;[exact EF|].
 eapply (step_zero_value _ (up_parameters 6 P));[apply under;exact PHM|apply under;exact PMT|apply under;exact PCY| | |].
 - eapply left_equality;[apply symmetry;exact EF|apply under;exact PBF].
 - match goal with |-derives ?C _=>pose proof (external_premise C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
    (ArithmeticEnvironmentAlignmentProgram.query j k E F) 0 Shift [Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
   eapply transport;[|exact HS];split;[exact EK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - eapply transport;[|apply under;exact PHG];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition successor_branch G P Y U k j E F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (BJ:derives G (Le j (worker_bound P))) (HP:derives G (at_code P Y U k i))
 (HG:derives G (get P E (Succ i) u)) :
 branch ArithmeticEnvironmentAlignmentProgram.step_rule G (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticEnvironmentAlignmentProgram.query j k E F) (result P Y U k j F (Succ i) u).
Proof.
 pose proof (push 6 (map_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 6 (map_bound P) G _ MT) as PMT;unfold raise in PMT;rewrite output_model_rename in PMT.
 pose proof (push 6 (map_bound P) G _ CY) as PCY;unfold raise in PCY;cbn [rename_formula] in PCY.
 pose proof (push 6 (map_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 6 (map_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite get_rename in PHG.
 pose proof (push 6 (map_bound P) G _ BJ) as PBJ;unfold raise in PBJ;cbn [rename_formula] in PBJ.
 pose proof (push 6 (map_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 rewrite limit_rename in PCY.
 unfold branch,raise;rewrite result_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 0 eq_refl (here _ _)) as EJ;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 1 eq_refl (here _ _)) as EK;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 2 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Lookup
   [Succ (Var 0);Var 1;binary GExtend (Var 2) (Var 4);binary GExtend (Var 3) (Var 5)] [j;k;E;F] 3 eq_refl (here _ _)) as EF end.
 cbn [nth] in EJ,EK,EE,EF.
 eapply cutoff_equal;[exact EJ|];eapply environment_equal;[exact EF|].
 eapply (step_successor_value _ (up_parameters 6 P));[apply under;exact PHM|apply under;exact PMT|apply under;exact PCY| | |apply under;exact PHP| |].
 - eapply left_equality;[apply symmetry;exact EF|apply under;exact PBF].
 - apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor;eapply left_equality;[apply symmetry;exact EJ|apply under;exact PBJ].
 - match goal with |-derives ?C _=>pose proof (recursive_premise C ArithmeticEnvironmentAlignmentProgram.step_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
    (ArithmeticEnvironmentAlignmentProgram.query j k E F) 0 Lookup [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HI end.
   eapply transport;[|exact HI];split;[apply eq_reflexivity|split;[exact EK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|apply under;exact PHG];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticAlignedLookupCases.
Print Assumptions ArithmeticAlignedLookupCases.base_branch.
Print Assumptions ArithmeticAlignedLookupCases.successor_branch.
