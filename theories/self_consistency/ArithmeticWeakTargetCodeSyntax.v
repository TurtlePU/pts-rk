(** Bounded input-code induction for the literal WeakTarget relation.
    Context, node-count and affine code reserves vary within fixed bounds. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSubstitutionCodeEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax.
Module ArithmeticWeakTargetCodeSyntax.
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
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticWeakTargetCodeSetup.ArithmeticWeakTargetCodeSetup.
Definition weak:=ArithmeticWeakTargetNodesSyntax.weak.
Definition weak_rename:=ArithmeticWeakTargetNodesSyntax.weak_rename.
Definition weak_subst:=ArithmeticWeakTargetNodesSyntax.weak_subst.
Definition inputs W R V T N H K S C t n d u s e:=(And (ArithmeticTermNodesProgram.fact N H t s) (And (fact R (Succ W) Scope [n;t]) (And (weak V T n t d u) (And (Le (Add n s) K) (And (Le s S) (And (Le (budget K S e s) C) (envelope e t))))))).
Definition data_source_count G W R V T N H K S C t n d u s e (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (ArithmeticTermNodesProgram.fact N H t s).
Proof. exact (and_left _ _ _ HI). Defined.
Definition data_source_scope G W R V T N H K S C t n d u s e (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (fact R (Succ W) Scope [n;t]).
Proof. eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_weak G W R V T N H K S C t n d u s e (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (weak V T n t d u).
Proof. eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_context G W R V T N H K S C t n d u s e (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (Le (Add n s) K).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_ceiling G W R V T N H K S C t n d u s e (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (Le s S).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_reserve G W R V T N H K S C t n d u s e (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (Le (budget K S e s) C).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact (and_left _ _ _ HI). Defined.
Definition data_source G W R V T N H K S C t n d u s e (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (envelope e t).
Proof. eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; eapply and_right in HI; exact HI. Defined.
Lemma inputs_rename W R V T N H K S C t n d u s e f : rename_formula f (inputs W R V T N H K S C t n d u s e)=inputs (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f S) (rename_term f C) (rename_term f t) (rename_term f n) (rename_term f d) (rename_term f u) (rename_term f s) (rename_term f e).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.fact_rename,fact_rename,weak_rename;reflexivity. Qed.
Lemma inputs_subst W R V T N H K S C t n d u s e f : subst_formula f (inputs W R V T N H K S C t n d u s e)=inputs (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f N) (subst_term f H) (subst_term f K) (subst_term f S) (subst_term f C) (subst_term f t) (subst_term f n) (subst_term f d) (subst_term f u) (subst_term f s) (subst_term f e).
Proof. unfold inputs;cbn [subst_formula];rewrite ArithmeticTermNodesProgram.fact_subst,fact_subst,weak_subst;reflexivity. Qed.
Definition inputs_t G W R V T N H K S C t n d u s e z (HE:derives G (Eq t z)) (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (inputs W R V T N H K S C z n d u s e).
Proof. pose proof (eq_subst G t z (inputs (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term N) (shift_term H) (shift_term K) (shift_term S) (shift_term C) (Var 0) (shift_term n) (shift_term d) (shift_term u) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI). Defined.
Definition inputs_n G W R V T N H K S C t n d u s e z (HE:derives G (Eq n z)) (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (inputs W R V T N H K S C t z d u s e).
Proof. pose proof (eq_subst G n z (inputs (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term N) (shift_term H) (shift_term K) (shift_term S) (shift_term C) (shift_term t) (Var 0) (shift_term d) (shift_term u) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI). Defined.
Definition inputs_d G W R V T N H K S C t n d u s e z (HE:derives G (Eq d z)) (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (inputs W R V T N H K S C t n z u s e).
Proof. pose proof (eq_subst G d z (inputs (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term N) (shift_term H) (shift_term K) (shift_term S) (shift_term C) (shift_term t) (shift_term n) (Var 0) (shift_term u) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI). Defined.
Definition inputs_u G W R V T N H K S C t n d u s e z (HE:derives G (Eq u z)) (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (inputs W R V T N H K S C t n d z s e).
Proof. pose proof (eq_subst G u z (inputs (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term N) (shift_term H) (shift_term K) (shift_term S) (shift_term C) (shift_term t) (shift_term n) (shift_term d) (Var 0) (shift_term s) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI). Defined.
Definition inputs_s G W R V T N H K S C t n d u s e z (HE:derives G (Eq s z)) (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (inputs W R V T N H K S C t n d u z e).
Proof. pose proof (eq_subst G s z (inputs (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term N) (shift_term H) (shift_term K) (shift_term S) (shift_term C) (shift_term t) (shift_term n) (shift_term d) (shift_term u) (Var 0) (shift_term e))) as D.
 unfold inst in D;rewrite !inputs_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HI). Defined.
Definition point W R V T N H K S C t n d u s e:=Imp (inputs W R V T N H K S C t n d u s e) (result K S e s u).
Definition range V N C:=Add (Add V N) C.
Definition at_code W R V T N H K S C t:=ArithmeticBoundedQuantifierBlocks.alls 5 (range V N C)
 (point (up 5 W) (up 5 R) (up 5 V) (up 5 T) (up 5 N) (up 5 H) (up 5 K) (up 5 S) (up 5 C) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W R V T N H K S C:=at_code (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term N) (shift_term H) (shift_term K) (shift_term S) (shift_term C) (Var 0).
Lemma inputs_bounded W R V T N H K S C t n d u s e : bounded (inputs W R V T N H K S C t n d u s e).
Proof. unfold inputs;apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|].
 apply bounded_and;[apply fact_bounded|].
 apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 apply bounded_and;[constructor|].
 constructor. Qed.
Lemma at_bounded W R V T N H K S C t : bounded (at_code W R V T N H K S C t).
Proof. apply alls_bounded,bounded_imp;[apply inputs_bounded|constructor]. Qed.
Lemma point_rename W R V T N H K S C t n d u s e f : rename_formula f (point W R V T N H K S C t n d u s e)=point (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f S) (rename_term f C) (rename_term f t) (rename_term f n) (rename_term f d) (rename_term f u) (rename_term f s) (rename_term f e).
Proof. unfold point;cbn [rename_formula];rewrite inputs_rename,result_rename;reflexivity. Qed.
Lemma at_rename W R V T N H K S C t f : rename_formula f (at_code W R V T N H K S C t)=at_code (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f S) (rename_term f C) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst W R V T N H K S C t n d u s e f : subst_formula f (point W R V T N H K S C t n d u s e)=point (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f N) (subst_term f H) (subst_term f K) (subst_term f S) (subst_term f C) (subst_term f t) (subst_term f n) (subst_term f d) (subst_term f u) (subst_term f s) (subst_term f e).
Proof. unfold point;cbn [subst_formula];rewrite inputs_subst,result_subst;reflexivity. Qed.
Lemma at_subst W R V T N H K S C t f : subst_formula f (at_code W R V T N H K S C t)=at_code (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f N) (subst_term f H) (subst_term f K) (subst_term f S) (subst_term f C) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W R V T N H K S C t : inst t (property W R V T N H K S C)=at_code W R V T N H K S C t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W R V T N H K S C f : rename_formula (lift_rename f) (property W R V T N H K S C)=
 property (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f S) (rename_term f C).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W R V T N H K S C : past (property W R V T N H K S C)=
 before (property (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term N) (shift_term H) (shift_term K) (shift_term S) (shift_term C)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W R V T N H K S C t n d u s e
 (HP:derives G (at_code W R V T N H K S C t)) (HI:derives G (inputs W R V T N H K S C t n d u s e)) : derives G (result K S e s u).
Proof.
 pose (f:=fun z=>match z with 0=>e|1=>s|2=>u|3=>d|_=>n end).
 assert (BW:forall z,z<5->derives G (Le (f z) (range V N C))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold f,range.
 - eapply transitive;[|apply extend_left].
   eapply ArithmeticReplacementCodeBudget.input_reserve;exact (data_reserve G W R V T N H K S C t n d u s e HI).
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G H (Succ N) Context [t;s] 1 (data_source_count G W R V T N H K S C t n d u s e HI))|apply extend_left].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 3 (data_weak G W R V T N H K S C t n d u s e HI))|apply extend_right].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 2 (data_weak G W R V T N H K S C t n d u s e HI))|apply extend_right].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 0 (data_weak G W R V T N H K S C t n d u s e HI))|apply extend_right].
 }
 pose proof (assigned 5 G (range V N C) _ f BW HP) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ D HI).
Defined.
Definition prior G W R V T N H K S C t v n d u s e
 (HP:derives G (before (property W R V T N H K S C) t)) (HL:derives G (Le (Succ v) t))
 (HI:derives G (inputs W R V T N H K S C v n d u s e)) : derives G (result K S e s u).
Proof. pose proof (use_row G _ t v HP HL) as D;rewrite property_inst in D;exact (use_at G W R V T N H K S C v n d u s e D HI). Defined.
End ArithmeticWeakTargetCodeSyntax.
