(** Inversion exposes each annotation, body and application field in the
    same literal-support model. A sort exposes the original payload cap. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWorkerBodySortSupport ArithmeticTermNodesBounds ArithmeticScopeConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution ArithmeticTreeDeductions.
Module ArithmeticWorkerBodySortViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerBodySortSupport.ArithmeticWorkerBodySortSupport ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning.

Lemma leaf_size variable : local_count (body (leaf_rule variable))=2.
Proof. destruct variable;reflexivity. Qed.
Lemma node_size q : local_count (body (node_rule q))=3.
Proof. destruct q;reflexivity. Qed.
Definition leaf_selection variable : plan Context 1 (leaf_tag variable) program [leaf_rule variable].
Proof.
 destruct variable.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
Defined.
Definition node_selection q : plan Context 1 (tag q) program [node_rule q].
Proof.
 destruct q.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;apply done.

Defined.

Definition sort_bound G V H b a (M:derives G (model V H)) (F:derives G (fact V H b (unary TSort a))) : derives G (Le a b).
Proof.
 eapply (run [leaf_rule false] G V Zero Zero H (Succ V) (query b (unary TSort a)));[|].
 - split;[|exact tt]. unfold branch,raise;cbn [rename_formula].
   match goal with |-derives (?C::?J) _=>
   pose proof (argument _ (leaf_rule false) Zero Zero H (Succ V) Context [Var 0;unary TSort (Var 1)] [b;unary TSort a] 0 eq_refl (here J C)) as EB;
   pose proof (argument _ (leaf_rule false) Zero Zero H (Succ V) Context [Var 0;unary TSort (Var 1)] [b;unary TSort a] 1 eq_refl (here J C)) as EA;
   pose proof (tests _ (leaf_rule false) Zero Zero H (Succ V) _ (here J C)) as GU end.
   cbn [nth] in EB,EA;unfold up in EA;rewrite ArithmeticArgumentPruning.unary_rename in EA.
   eapply left_equality;[eapply ArithmeticTreeDeductions.unary_injective;exact EA|].
   eapply right_equality;[exact EB|eapply and_left;exact GU].
 - eapply prune;[exact (leaf_selection false)|reflexivity|];eapply member_instance;[exact M|eapply and_left;exact F|eapply and_right;exact F].
Defined.
Definition children G q V H b a c (M:derives G (model V H)) (F:derives G (fact V H b (binary (tag q) a c))) :
 derives G (And (fact V H b a) (fact V H b c)).
Proof.
 eapply (run [node_rule q] G V Zero Zero H (Succ V) (query b (binary (tag q) a c)));[|].
 - split;[|exact tt]. unfold branch,raise;cbn [rename_formula];rewrite !fact_rename.
   match goal with |-derives (?C::?J) _=>
   pose proof (argument _ (node_rule q) Zero Zero H (Succ V) Context [Var 0;binary (tag q) (Var 1) (Var 2)] [b;binary (tag q) a c] 0 eq_refl (here J C)) as EB;
   pose proof (argument _ (node_rule q) Zero Zero H (Succ V) Context [Var 0;binary (tag q) (Var 1) (Var 2)] [b;binary (tag q) a c] 1 eq_refl (here J C)) as EN;
   pose proof (recursive_premise _ (node_rule q) Zero Zero H (Succ V) _ 0 Context [Var 0;Var 1] ltac:(destruct q;cbn;lia) eq_refl (here J C)) as FA;
   pose proof (recursive_premise _ (node_rule q) Zero Zero H (Succ V) _ 1 Context [Var 0;Var 2] ltac:(destruct q;cbn;lia) eq_refl (here J C)) as FB end.
   cbn [nth] in EB,EN;unfold up in EN;rewrite binary_rename in EN. apply and_intro.
   + eapply ArithmeticFactTransport.transport;[|exact FA]. split;[exact EB|split;[eapply binary_first;exact EN|exact tt]].
   + eapply ArithmeticFactTransport.transport;[|exact FB]. split;[exact EB|split;[eapply binary_second;exact EN|exact tt]].
 - eapply prune;[exact (node_selection q)|reflexivity|];eapply member_instance;[exact M|eapply and_left;exact F|eapply and_right;exact F].
Defined.
End ArithmeticWorkerBodySortViews.
