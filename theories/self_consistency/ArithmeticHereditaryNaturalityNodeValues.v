(** Extract shifted input children and reuse the common binder/application
    replacement proof with the aligned environment relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityUse.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityBinder ArithmeticHereditaryNaturalityApplication ArithmeticShiftNodeView.
Module ArithmeticHereditaryNaturalityNodeValues.
Import ArithmeticHereditaryNaturalityBinder.ArithmeticHereditaryNaturalityBinder.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant.
Definition kind (lam:bool):=if lam then LamNode else PiNode.
Lemma kind_tag lam : tag (kind lam)=binder_tag lam.
Proof. destruct lam;reflexivity. Qed.
Lemma kind_next lam k : next (kind lam) k=Succ k.
Proof. destruct lam;reflexivity. Qed.
Definition aligned_binder G P lam r n E X a b a' b' k F s v (HM:derives G (conditions P))
 (HA:derives G (replace_result P r n E a a'))
 (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (HB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (BV:derives G (Le (binary (binder_tag lam) a' b') (worker_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P))) (HK:derives G (Le k n))
 (HE:derives G (aligned P (Succ k) k E F))
 (HI:derives G (shifted P (Succ k) (binary (binder_tag lam) a b) s))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;v])) :
 derives G (shifted P k (binary (binder_tag lam) a' b') v).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (completion_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite replace_result_rename in PHA.
 pose proof (push 2 (completion_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map] in PHS.
 pose proof (push 2 (completion_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite replace_result_rename,lifted_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 2 (completion_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV;rewrite binary_rename in PBV.
 pose proof (push 2 (completion_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX;rewrite lifted_rename in PBX.
 pose proof (push 2 (completion_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 2 (completion_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite aligned_rename in PHE;cbn [rename_term] in PHE.
 pose proof (push 2 (completion_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite fact_rename in PHT;cbn [map rename_term] in PHT.
 assert (HV:derives G (ArithmeticShiftNodeView.result (kind lam) (completion_bound P) (completion_table P) (Succ k) a b s)).
 { eapply ArithmeticShiftNodeView.node_view;[exact (completion_model G P HM)|rewrite kind_tag;exact HI]. }
 unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite shifted_rename,binary_rename.
 unfold ArithmeticShiftNodeView.point;rewrite kind_tag,kind_next.
 match goal with |-derives (?A::?C) _=>
  pose proof (and_left _ _ _ (here C A)) as EQ;
  pose proof (and_left _ _ _ (and_right _ _ _ (here C A))) as SA;
  pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as SB
 end.
 eapply (binder_value _ (up_parameters 2 P) true lam (up 2 r) (up 2 n) (up 2 E) (up 2 X) (up 2 a) (up 2 b) (up 2 a') (up 2 b') (up 2 k) (up 2 F) (Var 1) (Var 0) (up 2 v));
  [apply under;exact PHM|apply under;exact PHA|apply under;exact PHS|apply under;exact PHB|apply under;exact PBV|apply under;exact PBX|apply under;exact PHK|apply under;exact PHE|exact SA|exact SB|].
 eapply transport;[|apply under;exact PHT];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Definition aligned_application G P r n E f u f' u' v k F s w (HM:derives G (conditions P))
 (HF:derives G (replace_result P r n E f f'))
 (HU:derives G (replace_result P r n E u u'))
 (HA:derives G (apply_result P r n f' u' v))
 (BF:derives G (Le f' (worker_bound P))) (BU:derives G (Le u' (worker_bound P))) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n)) (HE:derives G (aligned P (Succ k) k E F))
 (HI:derives G (shifted P (Succ k) (binary TApp f u) s))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;w])) : derives G (shifted P k v w).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (completion_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replace_result_rename in PHF.
 pose proof (push 2 (completion_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite replace_result_rename in PHU.
 pose proof (push 2 (completion_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite apply_result_rename in PHA.
 pose proof (push 2 (completion_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 2 (completion_bound P) G _ BU) as PBU;unfold raise in PBU;cbn [rename_formula] in PBU.
 pose proof (push 2 (completion_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV.
 pose proof (push 2 (completion_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 2 (completion_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite aligned_rename in PHE;cbn [rename_term] in PHE.
 pose proof (push 2 (completion_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite fact_rename in PHT;cbn [map rename_term] in PHT.
 pose proof (ArithmeticShiftNodeView.node_view G AppNode (completion_bound P) (completion_table P) (Succ k) f u s (completion_model G P HM) HI) as HV.
 unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite shifted_rename.
 eapply (ArithmeticHereditaryNaturalityApplication.application_value _ (up_parameters 2 P) true (up 2 r) (up 2 n) (up 2 E) (up 2 f) (up 2 u) (up 2 f') (up 2 u') (up 2 v) (up 2 k) (up 2 F) (Var 1) (Var 0) (up 2 w));
  [apply under;exact PHM|apply under;exact PHF|apply under;exact PHU|apply under;exact PHA|apply under;exact PBF|apply under;exact PBU|apply under;exact PBV|apply under;exact PHK|apply under;exact PHE| | |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
 - eapply transport;[|apply under;exact PHT];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
End ArithmeticHereditaryNaturalityNodeValues.
Print Assumptions ArithmeticHereditaryNaturalityNodeValues.aligned_binder.
Print Assumptions ArithmeticHereditaryNaturalityNodeValues.aligned_application.
