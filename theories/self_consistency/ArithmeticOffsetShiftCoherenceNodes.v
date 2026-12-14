(** Combine recursive original Shifts between annotated offset outputs
    in the same fixed completion carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView.
Module ArithmeticOffsetShiftCoherenceNodes.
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
Definition values G P q k d a b x y v x' y' (HM:derives G (conditions P))
 (BU:derives G (Le (binary (tag q) x y) (offset_bound P))) (BV:derives G (Le v (offset_bound P)))
 (HA:derives G (at_code P a)) (HB:derives G (at_code P b))
 (FA:derives G (renamed P k d a x)) (FB:derives G (renamed P (next q k) d b y))
 (GA:derives G (renamed P k (Succ d) a x')) (GB:derives G (renamed P (next q k) (Succ d) b y'))
 (EV:derives G (Eq v (binary (tag q) x' y'))) : derives G (shifted P k (binary (tag q) x y) v).
Proof.
 eapply transport;[|eapply ArithmeticShiftConstructors.node;[exact (completion_model G P HM)|exact (use_at G P a k d x x' HA FA GA)|exact (use_at G P b (next q k) d y y' HB FB GB)|]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EV|exact tt]]].
 - eapply head_bound;[exact HM|exact (renamed_field G P k d a x 0 FA)|exact BU|eapply left_equality;[exact EV|exact BV]].
Defined.
Definition node G P q k d a b x y v (HM:derives G (conditions P))
 (BU:derives G (Le (binary (tag q) x y) (offset_bound P)))
 (HA:derives G (at_code P a)) (HB:derives G (at_code P b))
 (FA:derives G (renamed P k d a x)) (FB:derives G (renamed P (next q k) d b y))
 (HV:derives G (renamed P k (Succ d) (binary (tag q) a b) v)) : derives G (shifted P k (binary (tag q) x y) v).
Proof.
 pose proof (renamed_field G P k (Succ d) (binary (tag q) a b) v 3 HV) as BV.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (offset_bound P) G _ BU) as PBU;unfold raise in PBU;cbn [rename_formula] in PBU;rewrite binary_rename in PBU.
 pose proof (push 2 (offset_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV.
 pose proof (push 2 (offset_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite at_rename in PHA.
 pose proof (push 2 (offset_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite at_rename in PHB.
 pose proof (push 2 (offset_bound P) G _ FA) as PFA;unfold raise in PFA;rewrite renamed_rename in PFA.
 pose proof (push 2 (offset_bound P) G _ FB) as PFB;unfold raise in PFB;rewrite renamed_rename,next_rename in PFB.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (offset_table P) k (Succ d) a b v (offset_model G P HM) HV) as Hview.
 unfold ArithmeticOffsetShiftNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;rewrite shifted_rename,binary_rename.
 eapply (values _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PBU|apply under;exact PBV|
 apply under;exact PHA|apply under;exact PHB|apply under;exact PFA|apply under;exact PFB|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|eapply and_left;apply here].
Defined.
End ArithmeticOffsetShiftCoherenceNodes.
Print Assumptions ArithmeticOffsetShiftCoherenceNodes.node.
