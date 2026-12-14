(** Internal pair decomposition of certificate mass, including opaque input
    codes. Every recovered child has an actual fact in the same least graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCertificateMassProgram ArithmeticTermNodesBounds ArithmeticScopeConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticTreeCodes ArithmeticStructuralCallBounds ArithmeticPairDeductions.
Module ArithmeticCertificateMassViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning.

Import ArithmeticTreeCodes.ArithmeticTreeCodes.
Lemma opaque_size : local_count (body opaque_rule)=1.
Proof. reflexivity. Qed.
Lemma pair_size : local_count (body pair_rule)=4.
Proof. reflexivity. Qed.
Definition transport G V H t s u r (ET:derives G (Eq t u)) (ES:derives G (Eq s r))
 (HF:derives G (fact V H t s)) : derives G (fact V H u r).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF];split;[exact ET|split;[exact ES|exact tt]]. Defined.
Definition query_monotone G x y a b (HX:derives G (Le x y)) (HA:derives G (Le a b)) :
 derives G (Le (query x a) (query y b)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HX|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HA|apply reflexive]. Defined.
Definition point V H s a b i j:=And (Le (Succ (Add i j)) s) (And (fact V H a i) (fact V H b j)).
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
Definition introduce G V H s a b i j (HE:derives G (Le (Succ (Add i j)) s))
 (HA:derives G (fact V H a i)) (HB:derives G (fact V H b j)) : derives G (view V H s a b).
Proof.
 unfold view;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>j|_=>i end)).
 - intros [|[|z]] Hz;try lia;apply reflects;
   [exact (field_bound G H (Succ V) Context [b;j] 1 HB)|exact (field_bound G H (Succ V) Context [a;i] 1 HA)].
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition opaque_children G V H x y s (HM:derives G (model V H))
 (HF:derives G (fact V H (pair_term x y) s)) (ES:derives G (Eq s (Succ (pair_term x y)))) :
 derives G (view V H s x y).
Proof.
 assert (BC:derives G (Le (query (pair_term x y) s) V)).
 { apply reflects;eapply and_left;exact HF. }
 eapply introduce with (i:=Succ x) (j:=Succ y).
 - eapply right_equality;[apply symmetry;exact ES|];apply successor_monotone.
   eapply left_equality.
   + apply symmetry;eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor;apply arithmetic,addition_successor].
   + apply ArithmeticSerializationBounds.pair_sum.
 - apply opaque;[exact HM|].
   eapply transitive;[|exact BC];apply query_monotone.
   + apply forget_successor,ArithmeticPairDeductions.left_bound.
   + eapply right_equality;[apply symmetry;exact ES|apply successor_monotone,forget_successor,ArithmeticPairDeductions.left_bound].
 - apply opaque;[exact HM|].
   eapply transitive;[|exact BC];apply query_monotone.
   + apply forget_successor,ArithmeticPairDeductions.right_bound.
   + eapply right_equality;[apply symmetry;exact ES|apply successor_monotone,forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition opaque_branch G V H x y s (HM:derives G (model V H))
 (HF:derives G (fact V H (pair_term x y) s)) :
 branch opaque_rule G V Zero Zero H (Succ V) (query (pair_term x y) s) (view V H s x y).
Proof.
 pose proof (push 1 V G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 1 V G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF.
 unfold branch;rewrite opaque_size;unfold raise;rewrite view_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C opaque_rule Zero Zero H (Succ V) Context
 [Var 0;Succ (Var 0)] [pair_term x y;s] 0 eq_refl (here _ _)) as ET;
 pose proof (argument C opaque_rule Zero Zero H (Succ V) Context
 [Var 0;Succ (Var 0)] [pair_term x y;s] 1 eq_refl (here _ _)) as ES end.
 rewrite opaque_size in ET,ES;cbn [nth] in ET,ES.
 eapply opaque_children;[apply under;exact PM|apply under;exact PF|].
 apply symmetry;eapply ArithmeticEquality.transitivity;[apply successor,symmetry;exact ET|exact ES].
Defined.
Definition pair_branch G V H x y s : branch pair_rule G V Zero Zero H (Succ V)
 (query (pair_term x y) s) (view V H s x y).
Proof.
 unfold branch;rewrite pair_size;unfold raise;rewrite view_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C pair_rule Zero Zero H (Succ V) Context
 [pair_term (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [pair_term x y;s] 0 eq_refl (here _ _)) as ET;
 pose proof (argument C pair_rule Zero Zero H (Succ V) Context
 [pair_term (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [pair_term x y;s] 1 eq_refl (here _ _)) as ES;
 pose proof (recursive_premise C pair_rule Zero Zero H (Succ V) (query (pair_term x y) s)
 0 Context [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (recursive_premise C pair_rule Zero Zero H (Succ V) (query (pair_term x y) s)
 1 Context [Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 rewrite pair_size in ET,ES,HA,HB;cbn [nth] in ET,ES.
 eapply introduce.
 - eapply right_equality;[exact ES|apply reflexive].
 - eapply transport;[eapply ArithmeticPairDeductions.first;exact ET|apply eq_reflexivity|exact HA].
 - eapply transport;[eapply ArithmeticPairDeductions.second;exact ET|apply eq_reflexivity|exact HB].
Defined.
Definition pair_view G V H x y s (HM:derives G (model V H))
 (HF:derives G (fact V H (pair_term x y) s)) : derives G (view V H s x y).
Proof. eapply cases;[|exact HM|exact HF];split;[apply opaque_branch;assumption|];split;[apply pair_branch|exact tt]. Defined.
End ArithmeticCertificateMassViews.
