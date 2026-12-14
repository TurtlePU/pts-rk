(** The empty and extension cases construct original EnvShift from adjacent offset maps and the term-level offset bridge. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentView ArithmeticHereditaryConstructors ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence.
Module ArithmeticOffsetEnvironmentCoherenceNodes.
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
Definition empty_value G P d H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HF:derives G (mapped P (Succ d) (atom GEmpty) H)) : derives G (envshift P (atom GEmpty) H).
Proof.
 pose proof (ArithmeticOffsetEnvironmentView.empty_value G (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ d) H (mapping_model G P HM) HF) as HE.
 eapply transport;[|eapply ArithmeticHereditaryConstructors.shift_empty;[exact (target_model G P HM)|]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]].
 - eapply head_bound;[exact HC|exact (map_field G P (Succ d) (atom GEmpty) H 1 HF)|exact (map_field G P (Succ d) (atom GEmpty) H 1 HF)].
Defined.
Definition construct_node G P F a b d H X u (HM:derives G (conditions P)) (HC:derives G (cover P))
 (BF:derives G (Le (binary GExtend F b) (map_bound P))) (BH:derives G (Le H (map_bound P)))
 (EH:derives G (Eq H (binary GExtend X u)))
 (HP:derives G (envshift P F X))
 (HB:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (offset_parameters P) Zero d a b))
 (HU:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (offset_parameters P) Zero (Succ d) a u)) : derives G (envshift P (binary GExtend F b) H).
Proof.
 eapply transport;[|eapply ArithmeticHereditaryConstructors.shift_extension;[exact (target_model G P HM)|exact HP| |]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EH|exact tt]].
 - exact (ArithmeticOffsetShiftCoherence.adjacent G (offset_parameters P) Zero d a b u (coherence G P HM) HB HU).
 - eapply head_bound;[exact HC|exact BF|eapply left_equality;[exact EH|exact BH]].
Defined.
Definition node_value G P E F a b d H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (BF:derives G (Le (binary GExtend F b) (map_bound P)))
 (HP:derives G (at_code P E)) (HI:derives G (mapped P d E F))
 (HS:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (offset_parameters P) Zero d a b))
 (HH:derives G (mapped P (Succ d) (binary GExtend E a) H)) : derives G (envshift P (binary GExtend F b) H).
Proof.
 pose proof (map_field G P (Succ d) (binary GExtend E a) H 2 HH) as BH.
 pose proof (push 2 (map_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (map_bound P) G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
 pose proof (push 2 (map_bound P) G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
 pose proof (push 2 (map_bound P) G _ BH) as PH;unfold raise in PH;cbn [rename_formula] in PH.
 pose proof (push 2 (map_bound P) G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
 pose proof (push 2 (map_bound P) G _ HI) as PI;unfold raise in PI;rewrite mapped_rename in PI.
 pose proof (push 2 (map_bound P) G _ HS) as PS;unfold raise in PS;rewrite ArithmeticOffsetShiftCoherenceSetup.renamed_rename in PS.
 pose proof (ArithmeticOffsetEnvironmentView.node_view G (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) (Succ d) E a H (mapping_model G P HM) HH) as HV.
 unfold ArithmeticOffsetEnvironmentView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite envshift_rename,binary_rename.
 eapply (construct_node _ (up_parameters 2 P));[apply under;exact PM|apply under;exact PC|apply under;exact PF|apply under;exact PH| | |apply under;exact PS|].
 - eapply and_left;apply here.
 - eapply use_at;[apply under;exact PP|apply under;exact PI|eapply and_left;eapply and_right;apply here].
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticOffsetEnvironmentCoherenceNodes.
Print Assumptions ArithmeticOffsetEnvironmentCoherenceNodes.empty_value.
Print Assumptions ArithmeticOffsetEnvironmentCoherenceNodes.node_value.
