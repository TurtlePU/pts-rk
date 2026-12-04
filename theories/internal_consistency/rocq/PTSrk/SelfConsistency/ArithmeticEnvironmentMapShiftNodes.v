(** Construct the shifted empty and extension cases from both actual
    EnvShifts, using the original constructive shift-square completion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentMapShiftSyntax ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues.
Module ArithmeticEnvironmentMapShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentMapShiftSyntax.ArithmeticEnvironmentMapShiftSyntax.
Definition construct_node G P k D Q u v X Z (HM:derives G (conditions P))
 (HK:derives G (Le (Succ k) (worker_bound P))) (BX:derives G (Le X (worker_bound P))) (BZ:derives G (Le Z (worker_bound P)))
 (EX:derives G (Eq X (binary GExtend D u))) (EZ:derives G (Eq Z (binary GExtend Q v)))
 (HP:derives G (mapped P (Succ k) D Q)) (HS:derives G (shifted P (Succ k) u v)) : derives G (mapped P (Succ k) X Z).
Proof.
 eapply transport;[|eapply (extension _ P (Succ k));[exact HM|exact HK| | |exact HP|exact HS]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EZ|exact tt]]].
 - eapply left_equality;[exact EX|exact BX].
 - eapply left_equality;[exact EZ|exact BZ].
Defined.
Definition empty_value G P k X Z (HM:derives G (conditions P)) (HK:derives G (Le (Succ k) (worker_bound P)))
 (HX:derives G (envshift P (atom GEmpty) X)) (HZ:derives G (envshift P (atom GEmpty) Z)) : derives G (mapped P (Succ k) X Z).
Proof.
 pose proof (ArithmeticEnvironmentShiftValues.empty_value G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) X (worker_model G P HM) HX) as EX.
 pose proof (ArithmeticEnvironmentShiftValues.empty_value G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) Z (worker_model G P HM) HZ) as EZ.
 eapply transport;[|eapply (empty G P (Succ k));[exact HM|exact HK|exact (env_field G P (atom GEmpty) X 0 HX)]].
 split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EZ|exact tt]]].
Defined.
Definition entry_bound G W X D u (EX:derives G (Eq X (binary GExtend D u))) (BX:derives G (Le X W)) : derives G (Le u W).
Proof. eapply transitive;[apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor,second_bound|eapply left_equality;eassumption]. Defined.
Definition after_left G P k E F a b X Z D u (HM:derives G (conditions P))
 (HK:derives G (Le (Succ k) (worker_bound P))) (BX:derives G (Le X (worker_bound P))) (BZ:derives G (Le Z (worker_bound P)))
 (EX:derives G (Eq X (binary GExtend D u))) (HP:derives G (at_code P E))
 (HI:derives G (mapped P k E F)) (HX:derives G (envshift P E D)) (HS:derives G (shifted P k a b))
 (HL:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Shift [Zero;a;u]))
 (HZ:derives G (envshift P (binary GExtend F b) Z)) : derives G (mapped P (Succ k) X Z).
Proof.
 pose proof (push 2 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 2 (worker_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula rename_term] in PBX.
 pose proof (push 2 (worker_bound P) G _ BZ) as PBZ;unfold raise in PBZ;cbn [rename_formula rename_term] in PBZ.
 pose proof (push 2 (worker_bound P) G _ EX) as PEX;unfold raise in PEX;cbn [rename_formula] in PEX;rewrite binary_rename in PEX.
 pose proof (push 2 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 pose proof (push 2 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite mapped_rename in PHI.
 pose proof (push 2 (worker_bound P) G _ HX) as PHX;unfold raise in PHX;rewrite envshift_rename in PHX.
 pose proof (push 2 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 pose proof (push 2 (worker_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite fact_rename in PHL.
 cbn [map rename_term] in PHL.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) F b Z (worker_model G P HM) HZ) as HV.
 unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite mapped_rename;cbn [rename_term].
 eapply (construct_node _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PBX|apply under;exact PBZ|apply under;exact PEX| | |].
 - eapply and_left;apply here.
 - eapply use_at;[apply under;exact PHP|apply under;exact PHK|apply under;exact PHI|apply under;exact PHX|eapply and_left;eapply and_right;apply here].
 - eapply (square _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK| | |apply under;exact PHS|apply under;exact PHL|].
   + eapply entry_bound;[apply under;exact PEX|apply under;exact PBX].
   + apply under;exact (variable_bound 2 (worker_bound P) G 0 ltac:(lia)).
   + eapply and_right;eapply and_right;apply here.
Defined.
Definition node_value G P k E F a b X Z (HM:derives G (conditions P)) (HK:derives G (Le (Succ k) (worker_bound P)))
 (HP:derives G (at_code P E)) (HI:derives G (mapped P k E F)) (HS:derives G (shifted P k a b))
 (HX:derives G (envshift P (binary GExtend E a) X)) (HZ:derives G (envshift P (binary GExtend F b) Z)) : derives G (mapped P (Succ k) X Z).
Proof.
 pose proof (env_field G P (binary GExtend E a) X 1 HX) as BX.
 pose proof (env_field G P (binary GExtend F b) Z 1 HZ) as BZ.
 pose proof (push 2 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 2 (worker_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula rename_term] in PBX.
 pose proof (push 2 (worker_bound P) G _ BZ) as PBZ;unfold raise in PBZ;cbn [rename_formula rename_term] in PBZ.
 pose proof (push 2 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 pose proof (push 2 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite mapped_rename in PHI.
 pose proof (push 2 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 pose proof (push 2 (worker_bound P) G _ HZ) as PHZ;unfold raise in PHZ;rewrite envshift_rename in PHZ.
 rewrite binary_rename in PHZ.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) E a X (worker_model G P HM) HX) as HV.
 unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite mapped_rename;cbn [rename_term].
 eapply (after_left _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PBX|apply under;exact PBZ| |apply under;exact PHP|apply under;exact PHI| |apply under;exact PHS| |apply under;exact PHZ].
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticEnvironmentMapShiftNodes.
Print Assumptions ArithmeticEnvironmentMapShiftNodes.empty_value.
Print Assumptions ArithmeticEnvironmentMapShiftNodes.node_value.
