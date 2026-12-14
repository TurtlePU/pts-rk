(** Complete bounded code induction transports a pointwise environment map
    through both actual EnvShifts in one fixed map table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentMapShiftSyntax ArithmeticEnvironmentMapShiftNodes.
Module ArithmeticEnvironmentMapShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentMapShiftSyntax.ArithmeticEnvironmentMapShiftSyntax ArithmeticEnvironmentMapShiftNodes.ArithmeticEnvironmentMapShiftNodes.
Definition empty_branch G P k E F X Z (HM:derives G (conditions P))
 (HK:derives G (Le (Succ k) (worker_bound P)))
 (HX:derives G (envshift P E X)) (HZ:derives G (envshift P F Z)) :
 branch ArithmeticEnvironmentMapProgram.empty_rule G (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticEnvironmentMapProgram.query k E F) (mapped P (Succ k) X Z).
Proof.
 pose proof (push 1 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (map_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
 pose proof (push 1 (map_bound P) G _ HX) as PX;unfold raise in PX;rewrite envshift_rename in PX.
 pose proof (push 1 (map_bound P) G _ HZ) as PZ;unfold raise in PZ;rewrite envshift_rename in PZ.
 unfold branch,raise;rewrite mapped_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticEnvironmentMapProgram.empty_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [k;E;F] 0 eq_refl (here _ _)) as EK;
  pose proof (argument C ArithmeticEnvironmentMapProgram.empty_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [k;E;F] 1 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticEnvironmentMapProgram.empty_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;atom GEmpty;atom GEmpty] [k;E;F] 2 eq_refl (here _ _)) as EF end.
 cbn [nth] in EK,EE,EF.
 eapply transport;[|eapply (empty_value _ (up_parameters 1 P) (Var 0));[apply under;exact PM| | |]].
 - split;[apply successor;exact EK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - eapply left_equality;[apply successor,symmetry;exact EK|apply under;exact PK].
 - eapply transport;[|apply under;exact PX];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|apply under;exact PZ];split;[apply symmetry;exact EF|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition extension_branch G P k E F X Z (HM:derives G (conditions P))
 (HK:derives G (Le (Succ k) (worker_bound P)))
 (HP:derives G (before (property P) E))
 (HX:derives G (envshift P E X)) (HZ:derives G (envshift P F Z)) :
 branch ArithmeticEnvironmentMapProgram.extension_rule G (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticEnvironmentMapProgram.query k E F) (mapped P (Succ k) X Z).
Proof.
 pose proof (push 5 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (map_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
 pose proof (push 5 (map_bound P) G _ HX) as PX;unfold raise in PX;rewrite envshift_rename in PX.
 pose proof (push 5 (map_bound P) G _ HZ) as PZ;unfold raise in PZ;rewrite envshift_rename in PZ.
 pose proof (push 5 (map_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;rewrite mapped_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C ArithmeticEnvironmentMapProgram.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [k;E;F] 0 eq_refl (here _ _)) as EK;
  pose proof (argument C ArithmeticEnvironmentMapProgram.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [k;E;F] 1 eq_refl (here _ _)) as EE;
  pose proof (argument C ArithmeticEnvironmentMapProgram.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
   [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [k;E;F] 2 eq_refl (here _ _)) as EF end.
 cbn [nth] in EK,EE,EF.
 eapply transport;[|eapply (node_value _ (up_parameters 5 P) (Var 0));[apply under;exact PM| | | | | |]].
 - split;[apply successor;exact EK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - eapply left_equality;[apply successor,symmetry;exact EK|apply under;exact PK].
 - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact EE|apply first_bound]].
 - match goal with |-derives ?C _=>exact (recursive_premise C ArithmeticEnvironmentMapProgram.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
    (ArithmeticEnvironmentMapProgram.query k E F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) end.
 - match goal with |-derives ?C _=>exact (external_premise C ArithmeticEnvironmentMapProgram.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))
    (ArithmeticEnvironmentMapProgram.query k E F) 0 Shift [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
 - eapply transport;[|apply under;exact PX];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|apply under;exact PZ];split;[apply symmetry;exact EF|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition point_step G P E k F X Z (HM:derives G (conditions P)) (HP:derives G (before (property P) E))
 (HK:derives G (Le (Succ k) (worker_bound P))) (HI:derives G (mapped P k E F))
 (HX:derives G (envshift P E X)) (HZ:derives G (envshift P F Z)) : derives G (mapped P (Succ k) X Z).
Proof. eapply ArithmeticEnvironmentMapProgram.cases;[|exact (map_model G P HM)|exact HI].
 split;[exact (empty_branch G P k E F X Z HM HK HX HZ)|split;[exact (extension_branch G P k E F X Z HM HK HP HX HZ)|exact tt]]. Defined.
Definition at_step G P E (HM:derives G (conditions P)) (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro,imp_intro.
 eapply (point_step _ (up_parameters 4 P));[relax PM|relax PP|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_maps G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition through_shifts G P E k F X Z (HM:derives G (conditions P))
 (HK:derives G (Le (Succ k) (worker_bound P))) (HI:derives G (mapped P k E F))
 (HX:derives G (envshift P E X)) (HZ:derives G (envshift P F Z)) : derives G (mapped P (Succ k) X Z).
Proof. pose proof (all_elim G _ E (all_maps G P HM)) as HP;rewrite property_inst in HP;exact (use_at G P E k F X Z HP HK HI HX HZ). Defined.
Definition universal : derives []
 (All (All (All (All (All (All (All (All
  (let P:=EnvironmentMapParameters (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in Imp (conditions P) (All (property P))))))))))).
Proof. do 8 apply all_intro;apply imp_intro,all_maps,here. Defined.
End ArithmeticEnvironmentMapShift.
Print Assumptions ArithmeticEnvironmentMapShift.through_shifts.
Print Assumptions ArithmeticEnvironmentMapShift.universal.
