(** Construct the original variable Shift between adjacent offset outputs
    using the actual numeric witnesses recovered from both computations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations.
Module ArithmeticOffsetShiftCoherenceVariables.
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
Definition values G P k d i u v a j b l (HM:derives G (conditions P))
 (HK:derives G (Le k (offset_bound P))) (HU:derives G (Le u (offset_bound P))) (HV:derives G (Le v (offset_bound P)))
 (EU:derives G (Eq u (unary TVar a))) (EV:derives G (Eq v (unary TVar b)))
 (NU:derives G (fact (syntax_table P) (Succ (offset_bound P)) Natural [a;j]))
 (NV:derives G (fact (syntax_table P) (Succ (offset_bound P)) Natural [b;l]))
 (OU:derives G (ArithmeticIndexOffset.offset k d i j)) (OV:derives G (ArithmeticIndexOffset.offset k (Succ d) i l)) : derives G (shifted P k u v).
Proof.
 eapply transport;[|eapply ArithmeticShiftConstructors.variable;[exact (completion_model G P HM)|exact (export G P Natural [a;j] HM NU)|exact (export G P Natural [b;l] HM NV)|exact (ArithmeticIndexOffset.adjacent G k d i j l OU OV)|]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EU|split;[apply symmetry;exact EV|exact tt]]].
 - eapply head_bound;[exact HM|exact HK|eapply left_equality;[exact EU|exact HU]|eapply left_equality;[exact EV|exact HV]].
Defined.
Definition after_first G P k d a i u v b j (HM:derives G (conditions P))
 (HK:derives G (Le k (offset_bound P))) (HU:derives G (Le u (offset_bound P))) (HV:derives G (Le v (offset_bound P)))
 (HN:derives G (fact (syntax_table P) (Succ (offset_bound P)) Natural [a;i]))
 (EU:derives G (Eq u (unary TVar b)))
 (NU:derives G (fact (syntax_table P) (Succ (offset_bound P)) Natural [b;j]))
 (OU:derives G (ArithmeticIndexOffset.offset k d i j))
 (HF:derives G (renamed P k (Succ d) (unary TVar a) v)) : derives G (shifted P k u v).
Proof.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 2 (offset_bound P) G _ HU) as PHU;unfold raise in PHU;cbn [rename_formula] in PHU.
 pose proof (push 2 (offset_bound P) G _ HV) as PHV;unfold raise in PHV;cbn [rename_formula] in PHV.
 pose proof (push 2 (offset_bound P) G _ EU) as PEU;unfold raise in PEU;cbn [rename_formula] in PEU;rewrite unary_rename in PEU.
 pose proof (push 2 (offset_bound P) G _ NU) as PNU;unfold raise in PNU;rewrite fact_rename in PNU.
 pose proof (push 2 (offset_bound P) G _ OU) as POU;unfold raise in POU;rewrite ArithmeticIndexOffset.offset_rename in POU.
 cbn [map] in PNU.
 pose proof (ArithmeticOffsetShiftIndexView.variable_view G (offset_bound P) (syntax_table P) (offset_table P) k (Succ d) a i v
 (original_model G P HM) (offset_model G P HM) HN HF) as Hview.
 unfold ArithmeticOffsetShiftIndexSyntax.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;rewrite shifted_rename.
 eapply (values _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHU|apply under;exact PHV|
 apply under;exact PEU|eapply and_left;apply here|apply under;exact PNU|eapply and_left;eapply and_right;apply here|
 apply under;exact POU|eapply and_right;eapply and_right;apply here].
Defined.
Definition variable G P k d a i u v (HM:derives G (conditions P))
 (HN:derives G (fact (syntax_table P) (Succ (offset_bound P)) Natural [a;i]))
 (HU:derives G (renamed P k d (unary TVar a) u))
 (HV:derives G (renamed P k (Succ d) (unary TVar a) v)) : derives G (shifted P k u v).
Proof.
 pose proof (renamed_field G P k d (unary TVar a) u 0 HU) as BK.
 pose proof (renamed_field G P k d (unary TVar a) u 3 HU) as BU.
 pose proof (renamed_field G P k (Succ d) (unary TVar a) v 3 HV) as BV.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (offset_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula] in PBK.
 pose proof (push 2 (offset_bound P) G _ BU) as PBU;unfold raise in PBU;cbn [rename_formula] in PBU.
 pose proof (push 2 (offset_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV.
 pose proof (push 2 (offset_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite fact_rename in PHN.
 pose proof (push 2 (offset_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite renamed_rename,unary_rename in PHV.
 cbn [map] in PHN.
 pose proof (ArithmeticOffsetShiftIndexView.variable_view G (offset_bound P) (syntax_table P) (offset_table P) k d a i u
 (original_model G P HM) (offset_model G P HM) HN HU) as Hview.
 unfold ArithmeticOffsetShiftIndexSyntax.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;rewrite shifted_rename.
 eapply (after_first _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PBK|apply under;exact PBU|apply under;exact PBV|
 apply under;exact PHN|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|
 eapply and_right;eapply and_right;apply here|apply under;exact PHV].
Defined.
End ArithmeticOffsetShiftCoherenceVariables.
Print Assumptions ArithmeticOffsetShiftCoherenceVariables.variable.
