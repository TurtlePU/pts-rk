(** All six literal auxiliary offset clauses close the original-Shift
    induction on source codes. No recursive destination fact is assumed absent. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceVariables ArithmeticOffsetShiftCoherenceNodes.
Module ArithmeticOffsetShiftCoherenceSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOffsetShiftCoherenceSyntax.ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations.ArithmeticOffsetShiftCoherenceOperations.
Definition leaf_rule (variable above:bool):=if variable then ArithmeticOffsetShiftIndexView.variable_rule above else ArithmeticOffsetShiftProgram.sort_rule.
Definition leaf_size (variable above:bool):=if variable then ArithmeticOffsetShiftIndexView.locals above else 4.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_output (variable above:bool):=if variable then ArithmeticOffsetShiftIndexView.output above else Var 2.
Lemma local_size variable above : local_count (body (leaf_rule variable above))=leaf_size variable above.
Proof. destruct variable,above;reflexivity. Qed.
Definition leaf_step G variable above P t k d u v (HM:derives G (conditions P))
 (HU:derives G (renamed P k d t u)) (HV:derives G (renamed P k (Succ d) t v)) :
 branch (leaf_rule variable above) G (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;d;t;u]) (shifted P k u v).
Proof.
 set (l:=leaf_size variable above).
 pose proof (push l (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push l (offset_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite renamed_rename in PHU.
 pose proof (push l (offset_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite renamed_rename in PHV.
 pose proof (push l (offset_bound P) G _ (renamed_field G P k d t u 0 HU)) as PBK;unfold raise in PBK;cbn [rename_formula] in PBK.
 pose proof (push l (offset_bound P) G _ (renamed_field G P k d t u 3 HU)) as PBU;unfold raise in PBU;cbn [rename_formula] in PBU.
 unfold branch;rewrite local_size;fold l;unfold raise;rewrite shifted_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_rule variable above) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (leaf_output variable above)] [k;d;t;u] 2
 ltac:(destruct variable,above;reflexivity) (here _ _)) as HI;
 pose proof (argument C (leaf_rule variable above) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (leaf_output variable above)] [k;d;t;u] 3
 ltac:(destruct variable,above;reflexivity) (here _ _)) as HO;
 pose proof (external_premise C (leaf_rule variable above) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;d;t;u]) 0 Natural [Var 2;Var 3]
 ltac:(destruct variable,above;cbn;lia) ltac:(destruct variable,above;reflexivity) (here _ _)) as HN end.
 rewrite local_size in HI,HO,HN;fold l in HI,HO,HN;cbn [nth] in HI,HO.
 match goal with |-derives ?C _=>
 assert (Htarget:derives C (renamed (up_parameters l P) (up l k) (Succ (up l d)) (unary (leaf_tag variable) (Var 2)) (up l v))) end.
 - eapply transport;[|apply under;exact PHV].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
 - destruct variable.
   + eapply (ArithmeticOffsetShiftCoherenceVariables.variable _ (up_parameters l P));[apply under;exact PHM|exact HN| |exact Htarget].
     eapply transport;[|apply under;exact PHU].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
   + eapply (ArithmeticOffsetShiftCoherenceOperations.sort _ (up_parameters l P));[apply under;exact PHM|apply under;exact PBK|apply under;exact PBU|exact HN|apply symmetry;exact HO|exact Htarget].
Defined.
Definition node_step G P q t k d u v (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HU:derives G (renamed P k d t u)) (HV:derives G (renamed P k (Succ d) t v)) :
 branch (ArithmeticOffsetShiftProgram.node_rule q) G (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;d;t;u]) (shifted P k u v).
Proof.
 pose proof (push 6 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 6 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 6 (offset_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite renamed_rename in PHV.
 pose proof (push 6 (offset_bound P) G _ (renamed_field G P k d t u 3 HU)) as PBU;unfold raise in PBU;cbn [rename_formula] in PBU.
 unfold branch;rewrite ArithmeticOffsetShiftNodeView.node_size;unfold raise;rewrite shifted_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;d;t;u] 0 eq_refl (here _ _)) as HK;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;d;t;u] 1 eq_refl (here _ _)) as HD;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;d;t;u] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;d;t;u] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;d;t;u]) 0 Shift [Var 0;Var 1;Var 2;Var 4] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (recursive_premise C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;d;t;u]) 1 Shift [next q (Var 0);Var 1;Var 3;Var 5] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FB end.
 rewrite ArithmeticOffsetShiftNodeView.node_size in HK,HD,HI,HO,FA,FB;cbn [nth] in HK,HD,HI,HO.
 eapply transport;[|eapply (ArithmeticOffsetShiftCoherenceNodes.node _ (up_parameters 6 P));[apply under;exact PHM| | | | | |]].
 - split;[apply eq_reflexivity|split;[exact HO|split;[apply eq_reflexivity|exact tt]]].
 - eapply left_equality;[apply symmetry;exact HO|apply under;exact PBU].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply first_bound]].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply second_bound]].
 - eapply transport;[|exact FA];split;[exact HK|split;[exact HD|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact FB];split;[apply next_equal;exact HK|split;[exact HD|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|apply under;exact PHV].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticOffsetShiftCoherenceSteps.
Print Assumptions ArithmeticOffsetShiftCoherenceSteps.leaf_step.
Print Assumptions ArithmeticOffsetShiftCoherenceSteps.node_step.
