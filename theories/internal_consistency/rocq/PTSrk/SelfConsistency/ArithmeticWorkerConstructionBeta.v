(** The beta clause constructs its application by the recursive substitution
    result; both annotated target children are recovered from original Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticShiftNodeView ArithmeticHereditaryNaturalitySetup ArithmeticWorkerTransportBeta ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionUse.
Module ArithmeticWorkerConstructionBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.ArithmeticWorkerConstructionBounds.
Definition application_equal G P r n f g u k v (HE:derives G (Eq f g)) (HF:derives G (application_witness P r n f u k v)) : derives G (application_witness P r n g u k v).
Proof.
 pose proof (eq_subst G f g (application_witness (rename_parameters Datatypes.S P) (shift_term r) (shift_term n) (Var 0) (shift_term u) (shift_term k) (shift_term v))) as D.
 unfold inst in D;rewrite !application_witness_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HF).
Defined.
Definition from_parts G P r n a t u v k c d z
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [Succ r;n;binary TLam a t;u;v]))
 (IH:derives G (substitute_result P r Zero n t u v)) (NU:derives G (normal P n u))
 (HK:derives G (Le k n)) (BZ:derives G (Le z (range_bound P)))
 (SU:derives G (shifted P k u z))
 (BG:derives G (Le (binary TLam c d) (range_bound P))) (SD:derives G (shifted P (Succ k) t d)) :
 derives G (application_witness P (Succ r) (Succ n) (binary TLam c d) z k v).
Proof.
 assert (BK:derives G (Le k (range_bound P))) by (eapply transitive;[exact HK|exact (source_field G P Apply _ 1 HM HF)]).
 pose proof (ArithmeticWorkerConstructionUse.substitution G P r Zero n t u v k d z IH NU BK (second_child G P TLam c d BG) BZ (eq_reflexivity G Zero) HK SD SU) as HS.
 eapply ArithmeticWorkerTransportBeta.from_substitution;
 [exact (destination_model G P HM)|exact (application_cover G P HM)|exact (source_field G P Apply _ 0 HM HF)|exact (successor_bound G P n HM (ArithmeticWorkerConstructionOperations.source_field G P Apply _ 1 HF))|exact BG|exact BZ|exact HS].
Defined.
Definition construct G P r n a t u v k g z
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [Succ r;n;binary TLam a t;u;v]))
 (IH:derives G (substitute_result P r Zero n t u v)) (NU:derives G (normal P n u))
 (HK:derives G (Le k n)) (BZ:derives G (Le z (range_bound P)))
 (SU:derives G (shifted P k u z))
 (BG:derives G (Le g (range_bound P))) (SF:derives G (shifted P k (binary TLam a t) g)) :
 derives G (application_witness P (Succ r) (Succ n) g z k v).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ IH) as PIH;unfold raise in PIH;rewrite substitute_result_rename in PIH;cbn [map rename_term] in PIH;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PIH.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ NU) as PNU;unfold raise in PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PNU.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ BZ) as PBZ;unfold raise in PBZ;cbn [rename_formula] in PBZ;cbn [map rename_term] in PBZ;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBZ.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ SU) as PSU;unfold raise in PSU;rewrite shifted_rename in PSU;cbn [map rename_term] in PSU;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PSU.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ BG) as PBG;unfold raise in PBG;cbn [rename_formula] in PBG;cbn [map rename_term] in PBG;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBG.
 pose proof (ArithmeticShiftNodeView.node_view G LamNode _ _ k a t g (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM)) SF) as HV.
 unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite application_witness_rename;cbn [rename_term].
 eapply application_equal;[apply symmetry;eapply and_left;apply here|].
 eapply from_parts.
 - apply under;exact PHM.
 - apply under;exact PHF.
 - apply under;exact PIH.
 - apply under;exact PNU.
 - apply under;exact PHK.
 - apply under;exact PBZ.
 - apply under;exact PSU.
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PBG].
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticWorkerConstructionBeta.
Print Assumptions ArithmeticWorkerConstructionBeta.construct.
