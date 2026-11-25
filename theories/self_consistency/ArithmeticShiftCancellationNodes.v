(** Original binary insertion cancellation, including both annotated binder fields. The actual substitution node supplies its lifted replacement; recursive equality requires no extra Shift premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticShiftCancellationSyntax ArithmeticSubstitutionNodeView ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticCallCongruence.
Module ArithmeticShiftCancellationNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftCancellationSyntax.ArithmeticShiftCancellationSyntax ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition values G q W T k w a b x y u c d wb
 (HA:derives G (at_code W T a)) (HB:derives G (at_code W T b))
 (HL:derives G (fact T (Succ W) Shift [k;a;x])) (HR:derives G (fact T (Succ W) Shift [next q k;b;y]))
 (HP:derives G (ArithmeticSubstitutionNodeView.point q T (Succ W) k w x y u c d wb)) : derives G (Eq u (binary (tag q) a b)).
Proof.
 eapply ArithmeticEquality.transitivity;[eapply and_left;exact HP|].
 apply binary_equal.
 - eapply use_at;[exact HA|exact HL|eapply and_left;eapply and_right;eapply and_right;exact HP].
 - eapply use_at;[exact HB|exact HR|eapply and_right;eapply and_right;eapply and_right;exact HP]. Defined.
Definition node_value G q W T k w a b x y u (HM:derives G (model W T (Succ W)))
 (HA:derives G (at_code W T a)) (HB:derives G (at_code W T b))
 (HL:derives G (fact T (Succ W) Shift [k;a;x])) (HR:derives G (fact T (Succ W) Shift [next q k;b;y]))
 (HU:derives G (fact T (Succ W) Substitute [k;w;binary (tag q) x y;u])) : derives G (Eq u (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G q W T k w x y u HM HU) as Hview.
 pose proof (push 3 W G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 3 W G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
 pose proof (push 3 W G _ HL) as PL;unfold raise in PL;rewrite fact_rename in PL;cbn [map] in PL.
 pose proof (push 3 W G _ HR) as PR;unfold raise in PR;rewrite fact_rename in PR;cbn [map] in PR;rewrite next_rename in PR.
 unfold ArithmeticSubstitutionNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;cbn [rename_formula];rewrite binary_rename.
 eapply values;[relax PA|relax PB|relax PL|relax PR|apply here]. Defined.
Definition node_step G q W T k w t h u (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) t)) (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) :
 branch (clause q) G W T (Succ W) (invoke Shift [k;t;h]) (Eq u t).
Proof.
 pose proof (push 5 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 W G _ HU) as PU;unfold raise in PU;rewrite fact_rename in PU;cbn [map] in PU.
 unfold branch;rewrite local_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;h] 0 (head_exact q) (here _ _)) as HK;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;h] 1 (head_exact q) (here _ _)) as HI;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;h] 2 (head_exact q) (here _ _)) as HO;
 pose proof (first_premise C q T (Succ W) (invoke Shift [k;t;h]) (here _ _)) as HL;
 pose proof (second_premise C q T (Succ W) (invoke Shift [k;t;h]) (here _ _)) as HR
 end.
 rewrite local_size in HK,HI,HO;cbn [nth] in HK,HI,HO.
 eapply ArithmeticEquality.transitivity;[|exact HI].
 eapply node_value;[relax PM| | |exact HL|exact HR|].
 - eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply first_bound]].
 - eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply second_bound]].
 - eapply ArithmeticFactTransport.transport;[|relax PU].
   split;[apply symmetry;exact HK|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]]. Defined.

End ArithmeticShiftCancellationNodes.
