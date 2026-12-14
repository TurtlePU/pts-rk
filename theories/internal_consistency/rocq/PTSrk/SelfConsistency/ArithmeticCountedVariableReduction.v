(** All three literal original variable-substitution cases yield a common Standard reduction bounded by the replacement count. Numeric witnesses and cutoff guards are extracted from the actual clause; no variable semantics is postulated. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedSubstitutionModels ArithmeticCountedLeafReduction ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableValues ArithmeticClauseArguments ArithmeticConstructorInversion ArithmeticHornCases ArithmeticTreeDeductions ArithmeticCallCongruence.
Module ArithmeticCountedVariableReduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds.

Definition variable_branch G q P n k u v l idx a b
 (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HV:derives G (replacement P n u v l)) (HI:derives G (substituted P k u (unary TVar idx) a))
 (HA:derives G (Le a (sub_bound P))) (HB:derives G (Le b (sub_bound P))) :
 ArithmeticHornCases.branch (ArithmeticSubstitutionVariableCases.clause q) G (sub_bound P) (sub_table P) (Succ (sub_bound P))
 (invoke Substitute [k;v;unary TVar idx;b]) (ArithmeticCountedLeafReduction.result P n a b l).
Proof.
 pose proof (push (ArithmeticSubstitutionVariableCases.size q) (sub_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push (ArithmeticSubstitutionVariableCases.size q) (sub_bound P) G _ HN) as PN;unfold raise in PN;cbn [rename_formula] in PN.
 pose proof (push (ArithmeticSubstitutionVariableCases.size q) (sub_bound P) G _ HV) as PV;unfold raise in PV;rewrite replacement_rename in PV.
 pose proof (push (ArithmeticSubstitutionVariableCases.size q) (sub_bound P) G _ HI) as PI;unfold raise in PI;rewrite substituted_rename,unary_rename in PI.
 pose proof (push (ArithmeticSubstitutionVariableCases.size q) (sub_bound P) G _ HA) as PA;unfold raise in PA;cbn [rename_formula] in PA.
 pose proof (push (ArithmeticSubstitutionVariableCases.size q) (sub_bound P) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold ArithmeticHornCases.branch;rewrite ArithmeticSubstitutionVariableCases.local_size;unfold raise;rewrite ArithmeticCountedLeafReduction.result_rename.
 match goal with |-derives ?C _=>
 pose proof (ArithmeticClauseArguments.argument C (ArithmeticSubstitutionVariableCases.clause q) (sub_table P) (Succ (sub_bound P)) Substitute
 [Var 0;Var 1;unary TVar (Var 2);ArithmeticSubstitutionVariableCases.output q] [k;v;unary TVar idx;b] 0 (ArithmeticSubstitutionVariableCases.head_exact q) (here _ _)) as EK;
 pose proof (ArithmeticClauseArguments.argument C (ArithmeticSubstitutionVariableCases.clause q) (sub_table P) (Succ (sub_bound P)) Substitute
 [Var 0;Var 1;unary TVar (Var 2);ArithmeticSubstitutionVariableCases.output q] [k;v;unary TVar idx;b] 1 (ArithmeticSubstitutionVariableCases.head_exact q) (here _ _)) as EV;
 pose proof (ArithmeticClauseArguments.argument C (ArithmeticSubstitutionVariableCases.clause q) (sub_table P) (Succ (sub_bound P)) Substitute
 [Var 0;Var 1;unary TVar (Var 2);ArithmeticSubstitutionVariableCases.output q] [k;v;unary TVar idx;b] 2 (ArithmeticSubstitutionVariableCases.head_exact q) (here _ _)) as EI;
 pose proof (ArithmeticSubstitutionVariableCases.output_equation C q (sub_table P) (Succ (sub_bound P)) k v idx b (here _ _)) as EO;
 pose proof (ArithmeticSubstitutionVariableCases.input_fact C q (sub_table P) (Succ (sub_bound P)) (invoke Substitute [k;v;unary TVar idx;b]) (here _ _)) as NI
 end.
 rewrite ArithmeticSubstitutionVariableCases.local_size in EK,EV,EI,EO,NI;cbn [nth] in EK,EV,EI.
 unfold up in EI;rewrite unary_rename in EI.
 pose proof (ArithmeticTreeDeductions.unary_injective _ TVar _ _ EI) as EC.
 match goal with |-derives ?C _=>
 assert (NN:derives C (fact (up (ArithmeticSubstitutionVariableCases.size q) (sub_table P))
 (Succ (up (ArithmeticSubstitutionVariableCases.size q) (sub_bound P))) Natural
 [up (ArithmeticSubstitutionVariableCases.size q) idx;ArithmeticSubstitutionVariableCases.number q]))
 by (eapply ArithmeticCheckerFacts.two_equal;[exact EC|apply eq_reflexivity|exact NI])
 end.
 destruct q;cbn [ArithmeticSubstitutionVariableCases.size ArithmeticSubstitutionVariableCases.number ArithmeticSubstitutionVariableCases.output] in *.
 - eapply (ArithmeticCountedLeafReduction.identity _ true (up_parameters 4 P));[apply under;exact PM|apply under;exact PN|apply under;exact PA|apply under;exact PB| |].
   + eapply ArithmeticSubstitutionVariableValues.below_value;[apply ArithmeticCountedSubstitutionModels.sub_model;apply under;exact PM|exact NN| |apply under;exact PI].
     eapply right_equality;[exact EK|].
     match goal with |-derives ?C _=>exact (and_left _ _ _ (ArithmeticClauseArguments.tests C subst_below (sub_table P) (Succ (sub_bound P)) (invoke Substitute [k;v;unary TVar idx;b]) (here _ _))) end.
   + eapply ArithmeticEquality.transitivity;[apply symmetry;exact EO|].
     unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact EC].
 - eapply (ArithmeticCountedLeafReduction.selected _ (up_parameters 3 P));[apply under;exact PM|apply under;exact PN|apply under;exact PV| |].
   + eapply ArithmeticSubstitutionVariableValues.selected_value;[apply ArithmeticCountedSubstitutionModels.sub_model;apply under;exact PM| |apply under;exact PI].
     eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|exact EK|exact NN].
   + eapply ArithmeticEquality.transitivity;[apply symmetry;exact EO|exact EV].
 - eapply (ArithmeticCountedLeafReduction.identity _ true (up_parameters 5 P));[apply under;exact PM|apply under;exact PN|apply under;exact PA|apply under;exact PB| |apply symmetry;exact EO].
   eapply ArithmeticSubstitutionVariableValues.above_value;[apply ArithmeticCountedSubstitutionModels.sub_model;apply under;exact PM|exact NN| | |apply under;exact PI].
   + match goal with |-derives ?C _=>exact (ArithmeticClauseArguments.premise C subst_above (sub_table P) (Succ (sub_bound P))
      (invoke Substitute [k;v;unary TVar idx;b]) 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
   + eapply left_equality;[exact EK|].
     match goal with |-derives ?C _=>exact (and_left _ _ _ (ArithmeticClauseArguments.tests C subst_above (sub_table P) (Succ (sub_bound P)) (invoke Substitute [k;v;unary TVar idx;b]) (here _ _))) end.
Defined.
Definition variable G P n k u v l idx a b (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HV:derives G (replacement P n u v l)) (HI:derives G (substituted P k u (unary TVar idx) a))
 (HO:derives G (substituted P k v (unary TVar idx) b)) : derives G (ArithmeticCountedLeafReduction.result P n a b l).
Proof.
 eapply ArithmeticHornCases.run;[|exact (ArithmeticConstructorInversion.substitution_invert G TVar (sub_bound P) (sub_table P) (Succ (sub_bound P)) k v idx b (ArithmeticCountedSubstitutionModels.sub_model G P HM) HO)].
 change (ArithmeticHornCases.branches [subst_below;subst_selected;subst_above] G (sub_bound P) (sub_table P) (Succ (sub_bound P))
 (invoke Substitute [k;v;unary TVar idx;b]) (ArithmeticCountedLeafReduction.result P n a b l)).
 repeat split;try exact tt.
 all: first [eapply (variable_branch _ ArithmeticSubstitutionVariableCases.Below)|eapply (variable_branch _ ArithmeticSubstitutionVariableCases.Selected)|eapply (variable_branch _ ArithmeticSubstitutionVariableCases.Above)];[exact HM|exact HN|exact HV|exact HI|exact (sub_bound_field G P k u _ a 3 HI)|exact (sub_bound_field G P k v _ b 3 HO)].
Defined.

End ArithmeticCountedVariableReduction.
