(** Literal inversion of the structural counting graph. Leaf counts are one; every binary count decomposes as one plus both child counts, using actual accepted child facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticScopeConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
Module ArithmeticTermNodesViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTermNodesProgram.ArithmeticTermNodesProgram ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning.

Lemma leaf_size variable : local_count (body (leaf_rule variable))=1.
Proof. destruct variable;reflexivity. Qed.
Lemma node_size q : local_count (body (node_rule q))=4.
Proof. destruct q;reflexivity. Qed.
Definition leaf_selection variable : plan Context 0 (leaf_tag variable) program [leaf_rule variable].
Proof.
 destruct variable.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
Defined.
Definition node_selection q : plan Context 0 (tag q) program [node_rule q].
Proof.
 destruct q.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;apply done.

Defined.
Definition leaf_invert G variable V H a s (HM:derives G (model V H))
 (HF:derives G (fact V H (unary (leaf_tag variable) a) s)) :
 derives G (program_at [leaf_rule variable] V Zero Zero H (Succ V) (query (unary (leaf_tag variable) a) s)).
Proof.
 eapply prune;[apply leaf_selection|reflexivity|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition node_invert G q V H a b s (HM:derives G (model V H))
 (HF:derives G (fact V H (binary (tag q) a b) s)) :
 derives G (program_at [node_rule q] V Zero Zero H (Succ V) (query (binary (tag q) a b) s)).
Proof.
 eapply prune;[apply node_selection|reflexivity|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition leaf_branch G variable V H a s : branch (leaf_rule variable) G V Zero Zero H (Succ V)
 (query (unary (leaf_tag variable) a) s) (Eq s (Succ Zero)).
Proof.
 unfold branch;rewrite leaf_size;unfold raise;cbn [rename_formula rename_term].
 apply symmetry.
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_rule variable) Zero Zero H (Succ V) Context
 [unary (leaf_tag variable) (Var 0);Succ Zero] [unary (leaf_tag variable) a;s] 1 eq_refl (here _ _)) as E end.
 rewrite leaf_size in E;exact E.
Defined.
Definition leaf_count G variable V H a s (HM:derives G (model V H))
 (HF:derives G (fact V H (unary (leaf_tag variable) a) s)) : derives G (Eq s (Succ Zero)).
Proof. eapply run;[|exact (leaf_invert G variable V H a s HM HF)];split;[apply leaf_branch|exact tt]. Defined.
Definition point V H s a b i j:=And (Eq s (Succ (Add i j))) (And (fact V H a i) (fact V H b j)).
Definition view V H s a b:=exists_block 2 V (point (up 2 V) (up 2 H) (up 2 s) (up 2 a) (up 2 b) (Var 1) (Var 0)).
Lemma point_rename V H s a b i j f : rename_formula f (point V H s a b i j)=
 point (rename_term f V) (rename_term f H) (rename_term f s) (rename_term f a) (rename_term f b) (rename_term f i) (rename_term f j).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst V H s a b i j f : subst_formula f (point V H s a b i j)=
 point (subst_term f V) (subst_term f H) (subst_term f s) (subst_term f a) (subst_term f b) (subst_term f i) (subst_term f j).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma view_rename V H s a b f : rename_formula f (view V H s a b)=view (rename_term f V) (rename_term f H) (rename_term f s) (rename_term f a) (rename_term f b).
Proof. unfold view;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;cbn [lift_many lift_rename];reflexivity. Qed.
Lemma view_subst V H s a b f : subst_formula f (view V H s a b)=view (subst_term f V) (subst_term f H) (subst_term f s) (subst_term f a) (subst_term f b).
Proof. unfold view;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst;cbn [subst_term];rewrite !lifted_up;cbn [lifts lift_subst];reflexivity. Qed.
Definition introduce G V H s a b i j (HE:derives G (Eq s (Succ (Add i j))))
 (HA:derives G (fact V H a i)) (HB:derives G (fact V H b j)) : derives G (view V H s a b).
Proof.
 unfold view;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>j|_=>i end)).
 - intros [|[|z]] Hz;try lia;apply reflects;
   [exact (field_bound G H (Succ V) Context [b;j] 1 HB)|exact (field_bound G H (Succ V) Context [a;i] 1 HA)].
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition node_branch G q V H a b s : branch (node_rule q) G V Zero Zero H (Succ V)
 (query (binary (tag q) a b) s) (view V H s a b).
Proof.
 unfold branch;rewrite node_size;unfold raise;rewrite view_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q) Zero Zero H (Succ V) Context
 [binary (tag q) (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [binary (tag q) a b;s] 0 eq_refl (here _ _)) as ET;
 pose proof (argument C (node_rule q) Zero Zero H (Succ V) Context
 [binary (tag q) (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [binary (tag q) a b;s] 1 eq_refl (here _ _)) as ES;
 pose proof (recursive_premise C (node_rule q) Zero Zero H (Succ V) (query (binary (tag q) a b) s)
 0 Context [Var 0;Var 2] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (recursive_premise C (node_rule q) Zero Zero H (Succ V) (query (binary (tag q) a b) s)
 1 Context [Var 1;Var 3] ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as HB end.
 rewrite node_size in ET,ES,HA,HB;cbn [nth] in ET,ES;unfold up in ET;rewrite binary_rename in ET.
 eapply introduce;[apply symmetry;exact ES| |].
 - eapply ArithmeticTermNodesBounds.transport;[eapply binary_first;exact ET|apply eq_reflexivity|exact HA].
 - eapply ArithmeticTermNodesBounds.transport;[eapply binary_second;exact ET|apply eq_reflexivity|exact HB].
Defined.
Definition node_view G q V H a b s (HM:derives G (model V H))
 (HF:derives G (fact V H (binary (tag q) a b) s)) : derives G (view V H s a b).
Proof. eapply run;[|exact (node_invert G q V H a b s HM HF)];split;[apply node_branch|exact tt]. Defined.

End ArithmeticTermNodesViews.
