(** Append and original EnvShift views construct the original shifted append node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticStructuralCallBounds ArithmeticEnvironmentAppendShiftSyntax ArithmeticEnvironmentAppendView ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticHereditaryConstructors.
Module ArithmeticEnvironmentAppendShiftNodes.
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
Definition empty_value G P E Q J H (HM:derives G (conditions P)) (HLeft:derives G (envshift P E Q))
 (HY:derives G (envshift P (atom GEmpty) J)) (HH:derives G (appended P Q J H)) : derives G (envshift P E H).
Proof.
 pose proof (ArithmeticEnvironmentShiftValues.empty_value G (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) J (target_model G P HM) HY) as EJ.
 assert (HA:derives G (appended P Q (atom GEmpty) H)).
 { eapply transport;[|exact HH];split;[apply eq_reflexivity|split;[exact EJ|split;[apply eq_reflexivity|exact tt]]]. }
 pose proof (ArithmeticEnvironmentAppendView.empty_value G (append_bound P) (external_table P) (external_capacity P) (append_table P) Q H (append_model G P HM) HA) as EH.
 eapply transport;[|exact HLeft];split;[apply eq_reflexivity|split;[apply symmetry;exact EH|exact tt]].
Defined.
Definition construct_node G P F a H Y b (HM:derives G (conditions P)) (HC:derives G (cover P))
 (BF:derives G (Le (binary GExtend F a) (append_bound P))) (BH:derives G (Le H (append_bound P)))
 (EH:derives G (Eq H (binary GExtend Y b))) (HP:derives G (envshift P F Y))
 (HS:derives G (fact (completion_table P) (Succ (completion_bound P)) Shift [Zero;a;b])) : derives G (envshift P (binary GExtend F a) H).
Proof.
 eapply transport;[|eapply ArithmeticHereditaryConstructors.shift_extension;[exact (target_model G P HM)|exact HP|exact HS|]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EH|exact tt]].
 - eapply head_bound;[exact HC|exact BF|eapply left_equality;[exact EH|exact BH]].
Defined.
Definition after_shift G P E I F a Q D b H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (BF:derives G (Le (binary GExtend F a) (append_bound P)))
 (HP:derives G (at_code P I)) (HI:derives G (appended P E I F)) (HLeft:derives G (envshift P E Q)) (HY:derives G (envshift P I D))
 (HS:derives G (fact (completion_table P) (Succ (completion_bound P)) Shift [Zero;a;b]))
 (HH:derives G (appended P Q (binary GExtend D b) H)) : derives G (envshift P (binary GExtend F a) H).
Proof.
 pose proof (append_field G P Q (binary GExtend D b) H 2 HH) as BH.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite cover_rename in PC.
 pose proof (renaming _ _ Datatypes.S BF) as PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
 pose proof (renaming _ _ Datatypes.S BH) as PH;cbn [rename_formula] in PH.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite at_rename in PP.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite appended_rename in PI.
 pose proof (renaming _ _ Datatypes.S HLeft) as PX;rewrite envshift_rename in PX.
 pose proof (renaming _ _ Datatypes.S HY) as PY;rewrite envshift_rename in PY.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticEnvironmentAppendView.node_view G (append_bound P) (external_table P) (external_capacity P) (append_table P) Q D b H (append_model G P HM) HH)|].
 unfold shift_formula;rewrite envshift_rename,binary_rename.
 eapply construct_node;[relax PM|relax PC|relax PF|relax PH| | |relax PS].
 - eapply and_left;eapply and_right;apply here.
 - eapply use_at;[relax PP|relax PI|relax PX|relax PY|eapply and_right;eapply and_right;apply here].
Defined.
Definition node_value G P E I F a Q J H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (BF:derives G (Le (binary GExtend F a) (append_bound P)))
 (HP:derives G (at_code P I)) (HI:derives G (appended P E I F)) (HLeft:derives G (envshift P E Q))
 (HY:derives G (envshift P (binary GExtend I a) J)) (HH:derives G (appended P Q J H)) : derives G (envshift P (binary GExtend F a) H).
Proof.
 pose proof (push 2 (target_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (target_bound P) G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
 pose proof (push 2 (target_bound P) G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
 pose proof (push 2 (target_bound P) G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
 pose proof (push 2 (target_bound P) G _ HI) as PI;unfold raise in PI;rewrite appended_rename in PI.
 pose proof (push 2 (target_bound P) G _ HLeft) as PX;unfold raise in PX;rewrite envshift_rename in PX.
 pose proof (push 2 (target_bound P) G _ HH) as PH;unfold raise in PH;rewrite appended_rename in PH.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) I a J (target_model G P HM) HY) as HV.
 unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite envshift_rename,binary_rename.
 eapply (after_shift _ (up_parameters 2 P));[relax PM|relax PC|relax PF|relax PP|relax PI|relax PX| | |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
 - eapply transport;[|relax PH];split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticEnvironmentAppendShiftNodes.
Print Assumptions ArithmeticEnvironmentAppendShiftNodes.empty_value.
Print Assumptions ArithmeticEnvironmentAppendShiftNodes.node_value.
