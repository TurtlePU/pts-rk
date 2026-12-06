(** Construct intermediate head-path offsets from the original weak endpoint scope, and transport each original weak step in fixed models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadOffsetSetup ArithmeticWeakOffsetSetup ArithmeticWeakOffset ArithmeticWeakOffsetCarrier ArithmeticOffsetSubstitutionWitnesses ArithmeticScopeCarrier ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram.
Module ArithmeticHeadOffsetOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHeadOffsetSetup.ArithmeticHeadOffsetSetup.
Definition scoped P n t:=fact (input_table P) (Succ (input_bound P)) Scope [n;t].
Definition shifted P k v t a:=fact (offset_table P) (Succ (offset_bound P)) Shift [k;v;t;a].
Definition weak_source P n t d u:=fact (source_aux P) (Succ (source_bound P)) (slot WeakTarget) [n;t;d;u].
Definition weak_output P n a d b:=fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [n;a;d;b].
Lemma scoped_rename P n v f : rename_formula f (scoped P n v)=scoped (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. unfold scoped;rewrite fact_rename;reflexivity. Qed.
Lemma scoped_subst P n v f : subst_formula f (scoped P n v)=scoped (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. unfold scoped;rewrite fact_subst;reflexivity. Qed.
Lemma shifted_rename P k v t a f : rename_formula f (shifted P k v t a)=shifted (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f a).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P k v t a f : subst_formula f (shifted P k v t a)=shifted (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f a).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Lemma weak_source_rename P n t d u f : rename_formula f (weak_source P n t d u)=weak_source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold weak_source;rewrite fact_rename;reflexivity. Qed.
Lemma weak_source_subst P n t d u f : subst_formula f (weak_source P n t d u)=weak_source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold weak_source;rewrite fact_subst;reflexivity. Qed.
Lemma weak_output_rename P n a d b f : rename_formula f (weak_output P n a d b)=weak_output (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f d) (rename_term f b).
Proof. unfold weak_output;rewrite fact_rename;reflexivity. Qed.
Lemma weak_output_subst P n a d b f : subst_formula f (weak_output P n a d b)=weak_output (subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f d) (subst_term f b).
Proof. unfold weak_output;rewrite fact_subst;reflexivity. Qed.
Lemma scoped_bounded P n v : bounded (scoped P n v).
Proof. apply fact_bounded. Qed.

Definition source_to_input G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (input_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (scope_capacity G P HM)). Defined.
Definition source_to_offset G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (offset_bound P)).
Proof. eapply transitive;[exact (source_to_input G P HM)|exact (ArithmeticWeakOffsetCarrier.source_offset_bound G (weak_setup P) (weak_conditions G P HM))]. Defined.
Definition depth_bound G P e (HM:derives G (conditions P)) (HD:derives G (Le e (source_bound P))) : derives G (Le e (input_bound P)).
Proof. exact (transitive G _ _ _ HD (source_to_input G P HM)). Defined.
Definition weak_scope G P n t d u (HM:derives G (conditions P)) (HF:derives G (weak_source P n t d u)) : derives G (scoped P n u).
Proof.
 eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.WeakRead true);
 [exact (source_to_input G P HM)|exact (source_model G P HM)|exact (input_model G P HM)|exact (source_auxiliary G P HM)|exact HF|].
 eapply ArithmeticScopeCarrier.head_bound;[exact (scope_capacity G P HM)| |].
 - apply reflects;exact (field_bound G (source_aux P) (Succ (source_bound P)) (slot WeakTarget) [n;t;d;u] 0 HF).
 - apply reflects;exact (field_bound G (source_aux P) (Succ (source_bound P)) (slot WeakTarget) [n;t;d;u] 3 HF). Defined.
Definition intermediate P k e u:=BEx (offset_bound P) (shifted (rename_parameters Datatypes.S P) (shift_term k) (shift_term e) (shift_term u) (Var 0)).
Lemma intermediate_rename P k e u f : rename_formula f (intermediate P k e u)=intermediate (rename_parameters f P) (rename_term f k) (rename_term f e) (rename_term f u).
Proof. unfold intermediate,BEx;cbn [rename_formula rename_term];rewrite shifted_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition new_offset G P n k e t d u (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HD:derives G (Le e (source_bound P))) (HF:derives G (weak_source P n t d u)) : derives G (intermediate P k e u).
Proof. exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G (ArithmeticWeakOffsetSetup.substitution_setup (weak_setup P)) n k e u
 (ArithmeticWeakOffsetSetup.substitution_conditions G (weak_setup P) (weak_conditions G P HM))
 (depth_bound G P e HM HD) HK (weak_scope G P n t d u HM HF)). Defined.
Definition weak_transport G P n k e t d u a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HD:derives G (Le e (source_bound P))) (HF:derives G (weak_source P n t d u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) : derives G (weak_output P (Add n e) a d b).
Proof.
 eapply (ArithmeticWeakOffset.offset_transport G (weak_setup P));[exact (weak_conditions G P HM)|exact HK|exact (depth_bound G P e HM HD)| |exact HI|exact HO].
 exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ WeakTarget [n;t;d;u]
 (source_to_input G P HM) (source_to_input G P HM) (source_model G P HM) (input_model G P HM)
 (source_auxiliary G P HM) (ArithmeticWeakOffsetSetup.source_auxiliary G (weak_setup P) (weak_conditions G P HM)) HF). Defined.
Definition unique G P n k e t a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HD:derives G (Le e (source_bound P))) (HS:derives G (scoped P n t))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e t b)) : derives G (Eq a b).
Proof. exact (ArithmeticWeakOffsetCarrier.unique G (weak_setup P) n k e t a b (weak_conditions G P HM) HK (depth_bound G P e HM HD) HS HI HO). Defined.

End ArithmeticHeadOffsetOperations.
