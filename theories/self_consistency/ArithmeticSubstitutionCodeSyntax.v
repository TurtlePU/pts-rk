(** Bounded changing-exponent induction for the original substitution graph. The exact argument count is fixed while its code and scope change under binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
Module ArithmeticSubstitutionCodeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Definition inputs W R N H K b C t n k a u s e:=(And (ArithmeticTermNodesProgram.fact N H t s) (And (ArithmeticTermNodesProgram.fact N H a b) (And (fact R (Succ W) Scope [Succ n;t]) (And (fact R (Succ W) Scope [n;a]) (And (fact R (Succ W) Substitute [k;a;t;u]) (And (Le (Add n s) K) (And (Le (budget K b e s) C) (And (envelope e t) (envelope e a))))))))).
Definition data_source_count G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (ArithmeticTermNodesProgram.fact N H t s).
Proof. exact (and_left _ _ _ HI). Defined.
Definition data_argument_count G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (ArithmeticTermNodesProgram.fact N H a b).
Proof. eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_source_scope G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (fact R (Succ W) Scope [Succ n;t]).
Proof. eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_argument_scope G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (fact R (Succ W) Scope [n;a]).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_substitution G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (fact R (Succ W) Substitute [k;a;t;u]).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_context G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (Le (Add n s) K).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_reserve G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (Le (budget K b e s) C).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_source G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (envelope e t).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_argument G W R N H K b C t n k a u s e (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (envelope e a).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact HI. Defined.
Lemma inputs_rename W R N H K b C t n k a u s e f : rename_formula f (inputs W R N H K b C t n k a u s e)=inputs (rename_term f W) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f b) (rename_term f C) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f a) (rename_term f u) (rename_term f s) (rename_term f e).
Proof. unfold inputs;cbn [rename_formula];rewrite !ArithmeticTermNodesProgram.fact_rename,!fact_rename;reflexivity. Qed.
Lemma inputs_subst W R N H K b C t n k a u s e f : subst_formula f (inputs W R N H K b C t n k a u s e)=inputs (subst_term f W) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f K) (subst_term f b) (subst_term f C) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f a) (subst_term f u) (subst_term f s) (subst_term f e).
Proof. unfold inputs;cbn [subst_formula];rewrite !ArithmeticTermNodesProgram.fact_subst,!fact_subst;reflexivity. Qed.
Definition inputs_t G W R N H K b C t n k a u s e z (HE:derives G (Eq t z)) (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (inputs W R N H K b C z n k a u s e).
Proof.
 pose proof (eq_subst G t z (inputs (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C) (Var 0) (shift_term n) (shift_term k) (shift_term a) (shift_term u) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI).
Defined.
Definition inputs_n G W R N H K b C t n k a u s e z (HE:derives G (Eq n z)) (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (inputs W R N H K b C t z k a u s e).
Proof.
 pose proof (eq_subst G n z (inputs (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C) (shift_term t) (Var 0) (shift_term k) (shift_term a) (shift_term u) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI).
Defined.
Definition inputs_k G W R N H K b C t n k a u s e z (HE:derives G (Eq k z)) (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (inputs W R N H K b C t n z a u s e).
Proof.
 pose proof (eq_subst G k z (inputs (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C) (shift_term t) (shift_term n) (Var 0) (shift_term a) (shift_term u) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI).
Defined.
Definition inputs_a G W R N H K b C t n k a u s e z (HE:derives G (Eq a z)) (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (inputs W R N H K b C t n k z u s e).
Proof.
 pose proof (eq_subst G a z (inputs (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C) (shift_term t) (shift_term n) (shift_term k) (Var 0) (shift_term u) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI).
Defined.
Definition inputs_u G W R N H K b C t n k a u s e z (HE:derives G (Eq u z)) (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (inputs W R N H K b C t n k a z s e).
Proof.
 pose proof (eq_subst G u z (inputs (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C) (shift_term t) (shift_term n) (shift_term k) (shift_term a) (Var 0) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI).
Defined.
Definition inputs_s G W R N H K b C t n k a u s e z (HE:derives G (Eq s z)) (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (inputs W R N H K b C t n k a u z e).
Proof.
 pose proof (eq_subst G s z (inputs (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C) (shift_term t) (shift_term n) (shift_term k) (shift_term a) (shift_term u) (Var 0) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI).
Defined.
Definition result_equal G K b e s d u v (HS:derives G (Eq s d)) (HU:derives G (Eq u v))
 (HR:derives G (result K b e s u)) : derives G (result K b e d v).
Proof.
 pose proof (eq_subst G s d (result (shift_term K) (shift_term b) (shift_term e) (Var 0) (shift_term u))) as D.
 unfold inst in D;rewrite !result_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 pose proof (D HS HR) as HD.
 pose proof (eq_subst G u v (result (shift_term K) (shift_term b) (shift_term e) (shift_term d) (Var 0))) as E.
 unfold inst in E;rewrite !result_subst in E;cbn [subst_term replace_zero] in E;rewrite !instantiate_shift_term in E;exact (E HU HD).
Defined.
Definition point W R N H K b C t n k a u s e:=Imp (inputs W R N H K b C t n k a u s e) (result K b e s u).
Definition range W N C:=Add (Add W N) C.
Definition at_code W R N H K b C t:=ArithmeticBoundedQuantifierBlocks.alls 6 (range W N C)
 (point (up 6 W) (up 6 R) (up 6 N) (up 6 H) (up 6 K) (up 6 b) (up 6 C) (up 6 t) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W R N H K b C:=at_code (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C) (Var 0).
Lemma inputs_bounded W R N H K b C t n k a u s e : bounded (inputs W R N H K b C t n k a u s e).
Proof. unfold inputs;apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|].
 apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|].
 apply bounded_and;[apply fact_bounded|].
 apply bounded_and;[apply fact_bounded|].
 apply bounded_and;[apply fact_bounded|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 constructor. Qed.
Lemma at_bounded W R N H K b C t : bounded (at_code W R N H K b C t).
Proof. apply alls_bounded,bounded_imp;[apply inputs_bounded|constructor]. Qed.
Lemma point_rename W R N H K b C t n k a u s e f : rename_formula f (point W R N H K b C t n k a u s e)=point (rename_term f W) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f b) (rename_term f C) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f a) (rename_term f u) (rename_term f s) (rename_term f e).
Proof. unfold point;cbn [rename_formula];rewrite inputs_rename,result_rename;reflexivity. Qed.
Lemma at_rename W R N H K b C t f : rename_formula f (at_code W R N H K b C t)=at_code (rename_term f W) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f b) (rename_term f C) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst W R N H K b C t n k a u s e f : subst_formula f (point W R N H K b C t n k a u s e)=point (subst_term f W) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f K) (subst_term f b) (subst_term f C) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f a) (subst_term f u) (subst_term f s) (subst_term f e).
Proof. unfold point;cbn [subst_formula];rewrite inputs_subst,result_subst;reflexivity. Qed.
Lemma at_subst W R N H K b C t f : subst_formula f (at_code W R N H K b C t)=at_code (subst_term f W) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f K) (subst_term f b) (subst_term f C) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W R N H K b C t : inst t (property W R N H K b C)=at_code W R N H K b C t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W R N H K b C f : rename_formula (lift_rename f) (property W R N H K b C)=
 property (rename_term f W) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f b) (rename_term f C).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W R N H K b C : past (property W R N H K b C)=
 before (property (shift_term W) (shift_term R) (shift_term N) (shift_term H) (shift_term K) (shift_term b) (shift_term C)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W R N H K b C t n k a u s e
 (HP:derives G (at_code W R N H K b C t))
 (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (result K b e s u).
Proof.
 pose (f:=fun z=>match z with 0=>e|1=>s|2=>u|3=>a|4=>k|_=>n end).
 assert (BW:forall z,z<6->derives G (Le (f z) (range W N C))).
 { intros [|[|[|[|[|[|z]]]]]] Hz;try lia;unfold f,range.
 - eapply transitive;[|apply extend_left].
   eapply ArithmeticReplacementCodeBudget.input_reserve;exact (data_reserve G W R N H K b C t n k a u s e HI).
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G H (Succ N) Context [t;s] 1 (data_source_count G W R N H K b C t n k a u s e HI))|apply extend_left].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Substitute [k;a;t;u] 3 (data_substitution G W R N H K b C t n k a u s e HI))|apply extend_right].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Substitute [k;a;t;u] 1 (data_substitution G W R N H K b C t n k a u s e HI))|apply extend_right].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Substitute [k;a;t;u] 0 (data_substitution G W R N H K b C t n k a u s e HI))|apply extend_right].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Scope [n;a] 0 (data_argument_scope G W R N H K b C t n k a u s e HI))|apply extend_right]. }
 pose proof (assigned 6 G (range W N C) _ f BW HP) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ D HI).
Defined.
Definition prior G W R N H K b C t v n k a u s e
 (HP:derives G (before (property W R N H K b C) t))
 (HL:derives G (Le (Succ v) t))
 (HI:derives G (inputs W R N H K b C v n k a u s e)) : derives G (result K b e s u).
Proof. pose proof (use_row G _ t v HP HL) as D;rewrite property_inst in D;exact (use_at G W R N H K b C v n k a u s e D HI). Defined.

End ArithmeticSubstitutionCodeSyntax.
