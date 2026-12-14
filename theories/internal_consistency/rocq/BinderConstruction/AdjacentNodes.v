(** The binder child uses the successor index obtained from the actual substitution link. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticShiftCancellationSyntax ArithmeticSubstitutionNodeView ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticCallCongruence.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionBinaryConstructors ArithmeticCallArguments.
From BinderConstruction Require Index AdjacentSyntax.

Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors AdjacentSyntax ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Lemma next_index G q W T k w wb (m:derives G(model W T (Succ W))) (ix:derives G(Index.at_index W T k w))
 (link:derives G(ArithmeticSubstitutionBinaryConstructors.link q T (Succ W) w wb)):
 derives G(Index.at_index W T (next q k) wb).
Proof. destruct q;[exact(Index.next _ _ _ _ _ _ m ix link)|exact(Index.next _ _ _ _ _ _ m ix link)|].
 pose(z:=eq_subst G w wb (Index.at_index (shift_term W)(shift_term T)(shift_term k)(Var 0))).
 unfold inst in z;rewrite !Index.index_sub,!instantiate_shift_term in z;exact(z link ix).
Qed.
Lemma advance q k : next q (Succ k)=Succ(next q k).
Proof. destruct q;reflexivity. Qed.
Definition values G q W T k w a b x y u c d wb
 (md:derives G(model W T (Succ W))) (ix:derives G(Index.at_index W T k w))
 (HA:derives G (at_code W T a)) (HB:derives G (at_code W T b))
 (HL:derives G (fact T (Succ W) Shift [Succ k;a;x])) (HR:derives G (fact T (Succ W) Shift [next q (Succ k);b;y]))
 (HP:derives G (ArithmeticSubstitutionNodeView.point q T (Succ W) k w x y u c d wb)) : derives G (Eq u (binary (tag q) a b)).
Proof.
 eapply ArithmeticEquality.transitivity;[eapply and_left;exact HP|].
 apply binary_equal.
 - eapply use_at;[exact HA|exact ix|exact HL|eapply and_left;eapply and_right;eapply and_right;exact HP].
 - eapply use_at;[exact HB|exact(next_index _ q _ _ _ _ _ md ix (and_left _ _ _ (and_right _ _ _ HP)))|rewrite <-advance;exact HR|eapply and_right;eapply and_right;eapply and_right;exact HP]. Defined.
Definition node_value G q W T k w a b x y u (HM:derives G (model W T (Succ W)))
 (ix:derives G(Index.at_index W T k w))
 (HA:derives G (at_code W T a)) (HB:derives G (at_code W T b))
 (HL:derives G (fact T (Succ W) Shift [Succ k;a;x])) (HR:derives G (fact T (Succ W) Shift [next q (Succ k);b;y]))
 (HU:derives G (fact T (Succ W) Substitute [k;w;binary (tag q) x y;u])) : derives G (Eq u (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G q W T k w x y u HM HU) as Hview.
 pose proof(push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof(push 3 W G _ ix) as PI;unfold raise in PI;rewrite Index.index_ren in PI.
 pose proof (push 3 W G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 3 W G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
 pose proof (push 3 W G _ HL) as PL;unfold raise in PL;rewrite fact_rename in PL;cbn [map] in PL.
 pose proof (push 3 W G _ HR) as PR;unfold raise in PR;rewrite fact_rename in PR;cbn [map] in PR;rewrite next_rename in PR.
 unfold ArithmeticSubstitutionNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;cbn [rename_formula];rewrite binary_rename.
 eapply values;[relax PM|relax PI|relax PA|relax PB|relax PL|relax PR|apply here]. Defined.
Definition node_step G q W T k w t h u (HM:derives G (model W T (Succ W)))
 (ix:derives G(Index.at_index W T k w)) (HP:derives G (before (property W T) t)) (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) :
 branch (clause q) G W T (Succ W) (invoke Shift [Succ k;t;h]) (Eq u t).
Proof.
 pose proof(push 5 W G _ ix) as PI;unfold raise in PI;rewrite Index.index_ren in PI.
 pose proof (push 5 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 W G _ HU) as PU;unfold raise in PU;rewrite fact_rename in PU;cbn [map] in PU.
 unfold branch;rewrite local_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [Succ k;t;h] 0 (head_exact q) (here _ _)) as HK;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [Succ k;t;h] 1 (head_exact q) (here _ _)) as HI;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [Succ k;t;h] 2 (head_exact q) (here _ _)) as HO;
 pose proof (first_premise C q T (Succ W) (invoke Shift [Succ k;t;h]) (here _ _)) as HL;
 pose proof (second_premise C q T (Succ W) (invoke Shift [Succ k;t;h]) (here _ _)) as HR
 end.
 rewrite local_size in HK,HI,HO;cbn [nth] in HK,HI,HO.
 eapply ArithmeticEquality.transitivity;[|exact HI].
 eapply (node_value _ q _ _ (up 5 k) (up 5 w));[relax PM|relax PI| | | | |].

 - eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply first_bound]].
 - eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply second_bound]].
 - eapply ArithmeticCallArguments.three_equal;[exact HK|apply eq_reflexivity|apply eq_reflexivity|exact HL].
 - eapply ArithmeticCallArguments.three_equal;[apply next_equal;exact HK|apply eq_reflexivity|apply eq_reflexivity|exact HR].
 - eapply ArithmeticFactTransport.transport;[|relax PU].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]]. Defined.

Print Assumptions node_step.
