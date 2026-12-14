(** Complete source-code induction proving that every accepted zero-offset
    output equals its original annotated source term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceVariables ArithmeticOffsetShiftCoherenceNodes ArithmeticOffsetShiftCoherenceSteps ArithmeticNaturalInjectivity ArithmeticCallCongruence ArithmeticTreeCodes ArithmeticOffsetShiftZeroSyntax.
Module ArithmeticOffsetShiftZero.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOffsetShiftCoherenceSyntax.ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations.ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftCoherenceSteps.ArithmeticOffsetShiftCoherenceSteps ArithmeticOffsetShiftZeroSyntax.ArithmeticOffsetShiftZeroSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallCongruence.ArithmeticCallCongruence.
Definition zero_code G W R a i b d (HM:derives G (model W R (Succ W)))
 (HA:derives G (fact R (Succ W) Natural [a;i])) (HB:derives G (fact R (Succ W) Natural [b;Add i d]))
 (HD:derives G (Eq d Zero)) : derives G (Eq b a).
Proof.
 eapply ArithmeticNaturalInjectivity.natural_injective;[exact HM| |exact HA].
 eapply two_equal;[apply eq_reflexivity| |exact HB].
 eapply ArithmeticEquality.transitivity;[apply addition_right;exact HD|apply arithmetic,addition_zero].
Defined.
Definition leaf_step G variable above P t k u (HM:derives G (conditions P)) :
 branch (leaf_rule variable above) G (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;Zero;t;u]) (Eq u t).
Proof.
 set (l:=leaf_size variable above).
 pose proof (push l (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 unfold branch;rewrite local_size;fold l;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_rule variable above) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (leaf_output variable above)] [k;Zero;t;u] 1
 ltac:(destruct variable,above;reflexivity) (here _ _)) as HD;
 pose proof (argument C (leaf_rule variable above) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (leaf_output variable above)] [k;Zero;t;u] 2
 ltac:(destruct variable,above;reflexivity) (here _ _)) as HI;
 pose proof (argument C (leaf_rule variable above) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (leaf_output variable above)] [k;Zero;t;u] 3
 ltac:(destruct variable,above;reflexivity) (here _ _)) as HO;
 pose proof (external_premise C (leaf_rule variable above) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;Zero;t;u]) 0 Natural [Var 2;Var 3]
 ltac:(destruct variable,above;cbn;lia) ltac:(destruct variable,above;reflexivity) (here _ _)) as HN end.
 rewrite local_size in HD,HI,HO,HN;fold l in HD,HI,HO,HN;cbn [nth] in HD,HI,HO.
 eapply ArithmeticEquality.transitivity;[apply symmetry;exact HO|].
 eapply ArithmeticEquality.transitivity;[|exact HI].
 destruct variable,above;try apply eq_reflexivity.
 unfold unary;apply pair_equal;[apply eq_reflexivity|].
 eapply zero_code;[exact (original_model _ (up_parameters l P) (under _ _ _ PHM))|exact HN| |exact HD].
 exact (external_premise _ ArithmeticOffsetShiftProgram.above_rule (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;Zero;t;u]) 1 Natural [Var 4;Add (Var 3) (Var 1)] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition node_step G P q t k u (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) :
 branch (ArithmeticOffsetShiftProgram.node_rule q) G (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;Zero;t;u]) (Eq u t).
Proof.
 pose proof (push 6 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 unfold branch;rewrite ArithmeticOffsetShiftNodeView.node_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;Zero;t;u] 1 eq_refl (here _ _)) as HD;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;Zero;t;u] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;Zero;t;u] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;Zero;t;u]) 0 Shift [Var 0;Var 1;Var 2;Var 4] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (recursive_premise C (ArithmeticOffsetShiftProgram.node_rule q) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))
 (invoke Shift [k;Zero;t;u]) 1 Shift [next q (Var 0);Var 1;Var 3;Var 5] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FB end.
 rewrite ArithmeticOffsetShiftNodeView.node_size in HD,HI,HO,FA,FB;cbn [nth] in HD,HI,HO.
 eapply ArithmeticEquality.transitivity;[apply symmetry;exact HO|].
 eapply ArithmeticEquality.transitivity;[|exact HI].
 unfold binary,unary;apply pair_equal;[apply eq_reflexivity|apply pair_equal].
 - eapply (use_at _ (up_parameters 6 P));[eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply first_bound]]|].
   eapply transport;[|exact FA];split;[apply eq_reflexivity|split;[exact HD|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply (use_at _ (up_parameters 6 P));[eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply second_bound]]|].
   eapply transport;[|exact FB];split;[apply eq_reflexivity|split;[exact HD|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition point_step G P t k u (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HU:derives G (renamed P k Zero t u)) : derives G (Eq u t).
Proof.
 eapply ArithmeticOffsetShiftProgram.cases;[|exact (offset_model G P HM)|exact HU].
 split;[exact (leaf_step G false false P t k u HM)|].
 split;[exact (leaf_step G true false P t k u HM)|].
 split;[exact (leaf_step G true true P t k u HM)|].
 split;[exact (node_step G P PiNode t k u HM HP)|].
 split;[exact (node_step G P LamNode t k u HM HP)|].
 split;[exact (node_step G P AppNode t k u HM HP)|exact tt].
Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PHM|relax PHP|apply here].
Defined.
Definition all_zero G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PHM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end.
 apply here.
Defined.
Definition zero_identity G P k t u (HM:derives G (conditions P)) (HU:derives G (renamed P k Zero t u)) : derives G (Eq u t).
Proof. pose proof (all_elim G _ t (all_zero G P HM)) as H;rewrite property_inst in H;exact (use_at G P t k u H HU). Defined.
Definition universal : derives [] (All (All (All (All (All
 (Imp (conditions (OffsetShiftCoherenceParameters (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))
 (All (property (OffsetShiftCoherenceParameters (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))))))).
Proof. repeat apply all_intro;apply imp_intro,all_zero,here. Defined.
End ArithmeticOffsetShiftZero.
Print Assumptions ArithmeticOffsetShiftZero.zero_identity.
Print Assumptions ArithmeticOffsetShiftZero.universal.
