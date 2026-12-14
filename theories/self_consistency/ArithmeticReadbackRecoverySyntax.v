(** Bounded portability invariant for both full readback relations.
    The original certificate code pays for hidden expansion steps. Exact raw
    counts, original source scope and separate context/count/code reserves
    accompany every recursive query; the target readback is the conclusion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
Module ArithmeticReadbackRecoverySyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition read P normal n t c v:=ArithmeticNormalizedFacts.fact (source_normal P) (Succ (source_normal_bound P))
 (ArithmeticReadbackFunctionSyntax.op normal) [n;t;c;v].
Definition result P normal n t c v:=ArithmeticNormalizedFacts.fact (target_normal P) (Succ (target_normal_bound P))
 (ArithmeticReadbackFunctionSyntax.op normal) [n;t;c;v].
Lemma read_rename P normal n t c v f : rename_formula f (read P normal n t c v)=read (rename_parameters f P) normal (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v).
Proof. unfold read;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma read_subst P normal n t c v f : subst_formula f (read P normal n t c v)=read (subst_parameters f P) normal (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v).
Proof. unfold read,ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma result_rename P normal n t c v f : rename_formula f (result P normal n t c v)=result (rename_parameters f P) normal (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v).
Proof. unfold result;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma result_subst P normal n t c v f : subst_formula f (result P normal n t c v)=result (subst_parameters f P) normal (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v).
Proof. unfold result,ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition data P normal c n t v s a e:=(And (read P normal n t c v) (And (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) t s) (And (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;t]) (And (Le (Add n (Succ c)) (context_limit P)) (And (Le s (Exp a)) (And (ArithmeticReadbackRawReserve.reserve (Succ Zero) a (Succ c) (count_limit P)) (And (ArithmeticReadbackStepReserve.kept (rate P) (code_limit P) e (Succ c)) (And (envelope e t) (And (Le v (Exp (code_limit P))) (Le c (certificate_limit P))))))))))).
Definition data_read G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (read P normal n t c v).
Proof. exact (and_left _ _ _ HI). Defined.
Definition data_count G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) t s).
Proof. apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_scope G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;t]).
Proof. apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_context G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (Le (Add n (Succ c)) (context_limit P)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_size G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (Le s (Exp a)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_count_reserve G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a (Succ c) (count_limit P)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_code_reserve G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (ArithmeticReadbackStepReserve.kept (rate P) (code_limit P) e (Succ c)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_input G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (envelope e t).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_output G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (Le v (Exp (code_limit P))).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition data_certificate G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) : derives G (Le c (certificate_limit P)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact HI. Defined.
Lemma data_rename P normal c n t v s a e f : rename_formula f (data P normal c n t v s a e)=data (rename_parameters f P) normal (rename_term f c) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f s) (rename_term f a) (rename_term f e).
Proof. unfold data;cbn [rename_formula];rewrite read_rename,ArithmeticTermNodesProgram.fact_rename,ArithmeticCheckerFacts.fact_rename,
 ArithmeticReadbackRawReserve.reserve_rename,ArithmeticReadbackStepReserve.kept_rename,envelope_rename;reflexivity. Qed.
Lemma data_subst P normal c n t v s a e f : subst_formula f (data P normal c n t v s a e)=data (subst_parameters f P) normal (subst_term f c) (subst_term f n) (subst_term f t) (subst_term f v) (subst_term f s) (subst_term f a) (subst_term f e).
Proof. unfold data;cbn [subst_formula];rewrite read_subst,ArithmeticTermNodesProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,
 ArithmeticReadbackRawReserve.reserve_subst,ArithmeticReadbackStepReserve.kept_subst,ArithmeticNaturalTotality.envelope_subst;reflexivity. Qed.
Lemma data_bounded P normal c n t v s a e : bounded (data P normal c n t v s a e).
Proof. apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|].
 apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|].
 apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|].
 repeat constructor.
Qed.
Definition point P normal c n t v s a e:=Imp (data P normal c n t v s a e) (result P normal n t c v).
Definition range P:=Add (Add (source_normal_bound P) (count_bound P)) (Add (count_limit P) (code_limit P)).
Definition at_code P normal c:=ArithmeticBoundedQuantifierBlocks.alls 6 (range P)
 (point (up_parameters 6 P) normal (up 6 c) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition joint P c:=And (at_code P true c) (at_code P false c).
Definition property P:=joint (rename_parameters Datatypes.S P) (Var 0).
Lemma at_bounded P normal c : bounded (at_code P normal c).
Proof. apply alls_bounded,bounded_imp;[apply data_bounded|apply ArithmeticNormalizedFacts.fact_bounded]. Qed.
Lemma joint_bounded P c : bounded (joint P c).
Proof. apply bounded_and;apply at_bounded. Qed.
Lemma range_rename P f : rename_term f (range P)=range (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma point_rename P normal c n t v s a e f : rename_formula f (point P normal c n t v s a e)=point (rename_parameters f P) normal (rename_term f c) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f s) (rename_term f a) (rename_term f e).
Proof. unfold point;cbn [rename_formula];rewrite data_rename,result_rename;reflexivity. Qed.
Lemma at_rename P normal c f : rename_formula f (at_code P normal c)=at_code (rename_parameters f P) normal (rename_term f c).
Proof. unfold at_code;rewrite all_block_rename,point_rename,range_rename,up_parameters_rename,up_rename;reflexivity. Qed.
Lemma joint_rename P c f : rename_formula f (joint P c)=joint (rename_parameters f P) (rename_term f c).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma range_subst P f : subst_term f (range P)=range (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma point_subst P normal c n t v s a e f : subst_formula f (point P normal c n t v s a e)=point (subst_parameters f P) normal (subst_term f c) (subst_term f n) (subst_term f t) (subst_term f v) (subst_term f s) (subst_term f a) (subst_term f e).
Proof. unfold point;cbn [subst_formula];rewrite data_subst,result_subst;reflexivity. Qed.
Lemma at_subst P normal c f : subst_formula f (at_code P normal c)=at_code (subst_parameters f P) normal (subst_term f c).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,range_subst,up_parameters_subst,lifted_up;reflexivity. Qed.
Lemma joint_subst P c f : subst_formula f (joint P c)=joint (subst_parameters f P) (subst_term f c).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst P c : inst c (property P)=joint P c.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite joint_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition data_c G P normal c n t v s a e x (EQ:derives G (Eq c x))
 (HI:derives G (data P normal c n t v s a e)) : derives G (data P normal x n t v s a e).
Proof.
 pose proof (eq_subst G c x (data (rename_parameters Datatypes.S P) normal (Var 0) (shift_term n) (shift_term t) (shift_term v) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !data_subst,!parameters_inst,!instantiate_shift_term in H;exact (H EQ HI).
Defined.
Definition data_n G P normal c n t v s a e x (EQ:derives G (Eq n x))
 (HI:derives G (data P normal c n t v s a e)) : derives G (data P normal c x t v s a e).
Proof.
 pose proof (eq_subst G n x (data (rename_parameters Datatypes.S P) normal (shift_term c) (Var 0) (shift_term t) (shift_term v) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !data_subst,!parameters_inst,!instantiate_shift_term in H;exact (H EQ HI).
Defined.
Definition data_t G P normal c n t v s a e x (EQ:derives G (Eq t x))
 (HI:derives G (data P normal c n t v s a e)) : derives G (data P normal c n x v s a e).
Proof.
 pose proof (eq_subst G t x (data (rename_parameters Datatypes.S P) normal (shift_term c) (shift_term n) (Var 0) (shift_term v) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !data_subst,!parameters_inst,!instantiate_shift_term in H;exact (H EQ HI).
Defined.
Definition data_v G P normal c n t v s a e x (EQ:derives G (Eq v x))
 (HI:derives G (data P normal c n t v s a e)) : derives G (data P normal c n t x s a e).
Proof.
 pose proof (eq_subst G v x (data (rename_parameters Datatypes.S P) normal (shift_term c) (shift_term n) (shift_term t) (Var 0) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !data_subst,!parameters_inst,!instantiate_shift_term in H;exact (H EQ HI).
Defined.
Definition data_s G P normal c n t v s a e x (EQ:derives G (Eq s x))
 (HI:derives G (data P normal c n t v s a e)) : derives G (data P normal c n t v x a e).
Proof.
 pose proof (eq_subst G s x (data (rename_parameters Datatypes.S P) normal (shift_term c) (shift_term n) (shift_term t) (shift_term v) (Var 0) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !data_subst,!parameters_inst,!instantiate_shift_term in H;exact (H EQ HI).
Defined.
Definition data_a G P normal c n t v s a e x (EQ:derives G (Eq a x))
 (HI:derives G (data P normal c n t v s a e)) : derives G (data P normal c n t v s x e).
Proof.
 pose proof (eq_subst G a x (data (rename_parameters Datatypes.S P) normal (shift_term c) (shift_term n) (shift_term t) (shift_term v) (shift_term s) (Var 0) (shift_term e))) as H.
 unfold inst in H;rewrite !data_subst,!parameters_inst,!instantiate_shift_term in H;exact (H EQ HI).
Defined.
Definition data_e G P normal c n t v s a e x (EQ:derives G (Eq e x))
 (HI:derives G (data P normal c n t v s a e)) : derives G (data P normal c n t v s a x).
Proof.
 pose proof (eq_subst G e x (data (rename_parameters Datatypes.S P) normal (shift_term c) (shift_term n) (shift_term t) (shift_term v) (shift_term s) (shift_term a) (Var 0))) as H.
 unfold inst in H;rewrite !data_subst,!parameters_inst,!instantiate_shift_term in H;exact (H EQ HI).
Defined.
Definition context_bound G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) :
 derives G (Le n (context_limit P)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (data_context G P normal c n t v s a e HI)]. Defined.
Definition log_bound G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) :
 derives G (Le a (count_limit P)).
Proof. exact (ArithmeticReadbackRawReserve.current G (Succ Zero) a (Succ c) (count_limit P) (data_count_reserve G P normal c n t v s a e HI)). Defined.
Definition exponent_bound G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) :
 derives G (Le e (code_limit P)).
Proof. apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) (Succ e) (Succ c) (code_limit P) (data_code_reserve G P normal c n t v s a e HI)). Defined.
Definition input_bound G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) :
 derives G (Le t (Exp (code_limit P))).
Proof. eapply ArithmeticRecoveredReadbackStep.output_code;apply and_intro;[exact (data_code_reserve G P normal c n t v s a e HI)|exact (data_input G P normal c n t v s a e HI)]. Defined.
Definition size_bound G P normal c n t v s a e (HI:derives G (data P normal c n t v s a e)) :
 derives G (Le s (Exp (count_limit P))).
Proof. eapply ArithmeticRecoveredReadbackStep.count_ceiling;[exact (data_count_reserve G P normal c n t v s a e HI)|exact (data_size G P normal c n t v s a e HI)]. Defined.
Definition use_at G P normal c n t v s a e (HP:derives G (at_code P normal c))
 (HI:derives G (data P normal c n t v s a e)) : derives G (result P normal n t c v).
Proof.
 pose (f:=fun i=>match i with 0=>e|1=>a|2=>s|3=>v|4=>t|_=>n end).
 pose proof (data_read G P normal c n t v s a e HI) as HF.
 pose proof (data_count G P normal c n t v s a e HI) as HS.
 assert (HB:forall i,i<6->derives G (Le (f i) (range P))).
 { intros [|[|[|[|[|[|i]]]]]] Hz;try lia;unfold f,range.
 - eapply transitive;[exact (exponent_bound G P normal c n t v s a e HI)|].
   eapply transitive;apply ArithmeticDigitBounds.extend_left.
 - eapply transitive;[exact (log_bound G P normal c n t v s a e HI)|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G (count_table P) (Succ (count_bound P)) Context [t;s] 1 HS)|].
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G (source_normal P) (Succ (source_normal_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;c;v] 3 HF)|].
   eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[apply reflects;exact (field_bound G (source_normal P) (Succ (source_normal_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;c;v] 1 HF)|].
   eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[apply reflects;exact (field_bound G (source_normal P) (Succ (source_normal_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;c;v] 0 HF)|].
   eapply transitive;apply ArithmeticAdditionCancellation.extend_right. }
 pose proof (assigned 6 G (range P) _ f HB HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ H HI).
Defined.
Definition prior G P normal c d n t v s a e (HP:derives G (before (property P) c))
 (HD:derives G (Le (Succ d) c)) (HI:derives G (data P normal d n t v s a e)) : derives G (result P normal n t d v).
Proof.
 pose proof (use_row G _ c d HP HD) as H;rewrite property_inst in H.
 eapply use_at;[destruct normal;[eapply and_left|eapply and_right];exact H|exact HI].
Defined.
End ArithmeticReadbackRecoverySyntax.
Print Assumptions ArithmeticReadbackRecoverySyntax.use_at.
Print Assumptions ArithmeticReadbackRecoverySyntax.prior.
