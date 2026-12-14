(** One bounded source-environment induction preserves paired readbacks through both actual maps. The original readback certificate bound is unchanged; all finite models and the readback-shift capacities remain explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackShiftSetup ArithmeticEnvironmentReadbackShiftSyntax ArithmeticEnvironmentReadbackShiftValues ArithmeticEnvironmentReadbackShiftNodes ArithmeticEnvironmentReadbackProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticReadbackShiftSetup ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticEnvironmentReadbackShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackShiftSetup.ArithmeticEnvironmentReadbackShiftSetup ArithmeticEnvironmentReadbackShiftSyntax.ArithmeticEnvironmentReadbackShiftSyntax.
Definition empty_step G P E n F b a v (HM:derives G (conditions P))
 (HA:derives G (mapped P E a)) (HV:derives G (mapped P F v))
 (HW:derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) a v b) (output_bound P))) :
 branch ArithmeticEnvironmentReadbackProgram.empty_rule G (input_bound P) (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P))
 (ArithmeticEnvironmentReadbackProgram.query n E F b) (output_reads P (Succ n) a v b).
Proof.
 pose proof (push 2 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite mapped_rename in PHA.
 pose proof (push 2 (input_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite mapped_rename in PHV.
 pose proof (push 2 (input_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,output_bound_rename in PHW;cbn [rename_term] in PHW.
 unfold branch,raise;rewrite output_reads_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.empty_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;atom GEmpty;atom GEmpty;Var 1] [n;E;F;b] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.empty_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;atom GEmpty;atom GEmpty;Var 1] [n;E;F;b] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.empty_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;atom GEmpty;atom GEmpty;Var 1] [n;E;F;b] 2 eq_refl (here _ _)) as EF;
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.empty_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;atom GEmpty;atom GEmpty;Var 1] [n;E;F;b] 3 eq_refl (here _ _)) as EB
 end.
 cbn [nth] in EN,EE,EF,EB.
 eapply (ArithmeticEnvironmentReadbackShiftValues.empty _ (up_parameters 2 P));[relax PHM| | |relax PHW].
 - eapply transport;[|relax PHA];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|relax PHV];split;[apply symmetry;exact EF|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition extension_step G P E n F b a v (HM:derives G (conditions P))
 (HP:derives G (before (property P) E))
 (HA:derives G (mapped P E a)) (HV:derives G (mapped P F v))
 (HW:derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) a v b) (output_bound P))) :
 branch ArithmeticEnvironmentReadbackProgram.extension_rule G (input_bound P) (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P))
 (ArithmeticEnvironmentReadbackProgram.query n E F b) (output_reads P (Succ n) a v b).
Proof.
 pose proof (push 7 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 7 (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 7 (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite mapped_rename in PHA.
 pose proof (push 7 (input_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite mapped_rename in PHV.
 pose proof (push 7 (input_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,output_bound_rename in PHW;cbn [rename_term] in PHW.
 unfold branch,raise;rewrite output_reads_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.extension_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;E;F;b] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.extension_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;E;F;b] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.extension_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;E;F;b] 2 eq_refl (here _ _)) as EF;
 pose proof (argument C ArithmeticEnvironmentReadbackProgram.extension_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P)) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;E;F;b] 3 eq_refl (here _ _)) as EB;
 pose proof (recursive_premise C ArithmeticEnvironmentReadbackProgram.extension_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P))
 (ArithmeticEnvironmentReadbackProgram.query n E F b) 0 Context [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HT;
 pose proof (external_premise C ArithmeticEnvironmentReadbackProgram.extension_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P))
 (ArithmeticEnvironmentReadbackProgram.query n E F b) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 4;Var 6;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HR;
 pose proof (ArithmeticRelativeHornArguments.tests C ArithmeticEnvironmentReadbackProgram.extension_rule (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P))
 (ArithmeticEnvironmentReadbackProgram.query n E F b) (here _ _)) as HG
 end.
 cbn [nth] in EN,EE,EF,EB.
 eapply (ArithmeticEnvironmentReadbackShiftNodes.extension _ (up_parameters 7 P) (up 7 n) (Var 1) (Var 2) (up 7 b) (Var 4) (Var 5) (Var 6) (up 7 a) (up 7 v)).
 - relax PHM.
 - eapply prior_value;[relax PHP|eapply right_equality;[exact EE|apply first_bound]].
 - eapply transport;[|exact HT];split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EB|exact tt]]]].
 - eapply transport;[|exact HR];split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply right_equality;[exact EB|eapply and_left;exact HG].
 - eapply transport;[|relax PHA];split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|relax PHV];split;[apply symmetry;exact EF|split;[apply eq_reflexivity|exact tt]].
 - relax PHW.
Defined.
Definition point_step G P E n F b a v (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) (HE:derives G (source_reads P n E F b))
 (HA:derives G (mapped P E a)) (HV:derives G (mapped P F v)) : derives G (output_reads P (Succ n) a v b).
Proof.
 pose proof (head_bound G P n E F b a v HE HA HV) as HW.
 eapply ArithmeticEnvironmentReadbackProgram.cases;[|exact (source_model G P HM)|exact HE].
 split;[exact (empty_step G P E n F b a v HM HA HV HW)|split;[exact (extension_step G P E n F b a v HM HP HA HV HW)|exact tt]].
Defined.
Definition at_step G P E (HM:derives G (conditions P)) (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 5 (range P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (range P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,here|apply under,here|apply here]. Defined.
Definition all_shift G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here. Defined.
Definition shift_reads G P E n F b a v (HM:derives G (conditions P))
 (HE:derives G (source_reads P n E F b)) (HA:derives G (mapped P E a)) (HV:derives G (mapped P F v)) : derives G (output_reads P (Succ n) a v b).
Proof.
 pose proof (all_elim G _ E (all_shift G P HM)) as HP;rewrite property_inst in HP.
 exact (use_at G P E n F b a v HP HE HA HV). Defined.
Definition universal P : derives [] (Imp (conditions P) (All (property P))).
Proof. apply imp_intro,all_shift,here. Defined.

End ArithmeticEnvironmentReadbackShift.
