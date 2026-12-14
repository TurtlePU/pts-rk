(** Construct intermediate substitutions from bounded offset-valid replacements and original weak-step scope. The active replacement may lie under any binder depth; all raw and weak models remain fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadSubstitutionSetup ArithmeticHeadReplacementSyntax ArithmeticHeadReplacementOriginal ArithmeticWeakSubstitution ArithmeticWeakSubstitutionSetup ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionTotality ArithmeticNormalizedProgram ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticSerializationCarrier.
Module ArithmeticHeadSubstitutionOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHeadSubstitutionSetup.ArithmeticHeadSubstitutionSetup.
Definition scoped:=ArithmeticHeadReplacementSyntax.valid.
Definition substituted P k v t a:=fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;a].
Definition weak_source P n t d u:=fact (source_aux P) (Succ (source_bound P)) (slot WeakTarget) [Succ n;t;d;u].
Definition weak_output P n a d b:=fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [n;a;d;b].
Lemma scoped_rename P n v f : rename_formula f (scoped P n v)=scoped (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. unfold scoped;rewrite ArithmeticHeadReplacementSyntax.valid_rename;reflexivity. Qed.
Lemma scoped_subst P n v f : subst_formula f (scoped P n v)=scoped (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. unfold scoped;rewrite ArithmeticHeadReplacementSyntax.valid_subst;reflexivity. Qed.
Lemma substituted_rename P k v t a f : rename_formula f (substituted P k v t a)=substituted (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f a).
Proof. unfold substituted;rewrite fact_rename;reflexivity. Qed.
Lemma substituted_subst P k v t a f : subst_formula f (substituted P k v t a)=substituted (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f a).
Proof. unfold substituted;rewrite fact_subst;reflexivity. Qed.
Lemma weak_source_rename P n t d u f : rename_formula f (weak_source P n t d u)=weak_source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold weak_source;rewrite fact_rename;reflexivity. Qed.
Lemma weak_source_subst P n t d u f : subst_formula f (weak_source P n t d u)=weak_source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold weak_source;rewrite fact_subst;reflexivity. Qed.
Lemma weak_output_rename P n a d b f : rename_formula f (weak_output P n a d b)=weak_output (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f d) (rename_term f b).
Proof. unfold weak_output;rewrite fact_rename;reflexivity. Qed.
Lemma weak_output_subst P n a d b f : subst_formula f (weak_output P n a d b)=weak_output (subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f d) (subst_term f b).
Proof. unfold weak_output;rewrite fact_subst;reflexivity. Qed.
Lemma scoped_bounded P n v : bounded (scoped P n v).
Proof. apply ArithmeticHeadReplacementSyntax.valid_bounded. Qed.
Definition original_valid G P n v (HM:derives G (conditions P)) (HV:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;v])) : derives G (scoped P n v).
Proof. exact (ArithmeticHeadReplacementOriginal.original G P n v HM HV). Defined.
Definition source_to_raw G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (raw_source_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (scope_capacity G P HM)). Defined.
Definition raw_to_sub G P (HM:derives G (conditions P)) : derives G (Le (raw_source_bound P) (sub_bound P)).
Proof. exact (ArithmeticRawSubstitutionStatic.source_to_target G (raw P) (raw_static G P HM)). Defined.
Definition source_to_sub G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (sub_bound P)).
Proof. exact (transitive G _ _ _ (source_to_raw G P HM) (raw_to_sub G P HM)). Defined.
Definition source_fact G P op xs (HM:derives G (conditions P)) (HF:derives G (fact (source_table P) (Succ (source_bound P)) op xs)) : derives G (fact (sub_table P) (Succ (sub_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_to_sub G P HM) (source_model G P HM) (substitution_model G P HM) HF). Defined.
Definition weak_scope G P n t d u (HM:derives G (conditions P)) (HF:derives G (weak_source P n t d u)) : derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ n;u]).
Proof.
 eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.WeakRead true);
 [exact (source_to_raw G P HM)|exact (source_model G P HM)|exact (raw_source_model G P HM)|exact (source_normalized G P HM)|exact HF|].
 eapply ArithmeticScopeCarrier.head_bound;[exact (scope_capacity G P HM)| |].
 - apply reflects;exact (field_bound G (source_aux P) (Succ (source_bound P)) (slot WeakTarget) [Succ n;t;d;u] 0 HF).
 - apply reflects;exact (field_bound G (source_aux P) (Succ (source_bound P)) (slot WeakTarget) [Succ n;t;d;u] 3 HF). Defined.
Definition intermediate P k v u:=BEx (sub_bound P) (substituted (rename_parameters Datatypes.S P) (shift_term k) (shift_term v) (shift_term u) (Var 0)).
Lemma intermediate_rename P k v u f : rename_formula f (intermediate P k v u)=intermediate (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f u).
Proof. unfold intermediate,BEx;cbn [rename_formula rename_term];rewrite substituted_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition introduce G P k v u a (HF:derives G (substituted P k v u a)) : derives G (intermediate P k v u).
Proof.
 apply (ex_intro _ _ a);cbn [inst subst_formula subst_term replace_zero];rewrite substituted_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[apply reflects;exact (field_bound G (sub_table P) (Succ (sub_bound P)) Substitute [k;v;u;a] 3 HF)|exact HF]. Defined.
Definition from_scoped G P n k v u n0 w d (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HB:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;w]))
 (HR:derives G (ArithmeticHeadReplacementSyntax.offset P d w v)) (HD:derives G (Le d n))
 (HV:derives G (fact (raw_scope_table P) (Succ (raw_scope_bound P)) Scope [n;v]))
 (HS:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ n;u])) : derives G (intermediate P k v u).
Proof.
 pose proof (ArithmeticRawSubstitutionTotality.at_offset G (ArithmeticRawSubstitutionStatic.specialize (raw P) n0 w) u n k d v
   (ArithmeticRawSubstitutionStatic.ready G (raw P) n0 w (raw_static G P HM) HB) HK HD HS HV HR) as D.
 unfold ArithmeticRawSubstitutionSyntax.certificate in D;eapply ex_elim;[exact D|].
 unfold shift_formula;rewrite intermediate_rename.
 eapply introduce;eapply and_right;eapply and_right;apply here. Defined.
Definition from_point G P n k v u n0 w d (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HP:derives G (ArithmeticHeadReplacementSyntax.point P n v n0 w d))
 (HS:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ n;u])) : derives G (intermediate P k v u).
Proof. eapply from_scoped;[exact HM|exact HK|eapply and_left;exact HP|eapply and_left;eapply and_right;exact HP|
 eapply and_left;eapply and_right;eapply and_right;exact HP|eapply and_right;eapply and_right;eapply and_right;exact HP|exact HS]. Defined.
Definition new_substitution G P n k v t d u (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HV:derives G (scoped P n v)) (HF:derives G (weak_source P n t d u)) : derives G (intermediate P k v u).
Proof.
 pose proof (weak_scope G P n t d u HM HF) as HS.
 pose proof (push 3 (raw_offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (raw_offset_bound P) G _ HK) as PK;unfold raise in PK.
 pose proof (push 3 (raw_offset_bound P) G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 unfold scoped,ArithmeticHeadReplacementSyntax.valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite intermediate_rename.
 eapply (from_point _ (up_parameters 3 P));[apply under;exact PM|apply under;exact PK|apply here|apply under;exact PS]. Defined.
Definition replacement_scope G P n v (HM:derives G (conditions P)) (HV:derives G (scoped P n v)) : derives G (fact (sub_table P) (Succ (sub_bound P)) Scope [n;v]).
Proof.
 eapply ArithmeticModelCarrier.original_fact;[|exact (ArithmeticRawSubstitutionStatic.scope_model G (raw P) (raw_static G P HM))|exact (substitution_model G P HM)|exact (ArithmeticHeadReplacementSyntax.current_scope G P n v HV)].
 eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|exact (ArithmeticRawSubstitutionStatic.serialization_capacity G (raw P) (raw_static G P HM))]. Defined.
Definition weak_transport G P n k v t d u a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HV:derives G (scoped P n v)) (HF:derives G (weak_source P n t d u))
 (HI:derives G (substituted P k v t a)) (HO:derives G (substituted P k v u b)) : derives G (weak_output P n a d b).
Proof.
 eapply (ArithmeticWeakSubstitution.substitute_transport _ (weak_setup P));[exact (weak_conditions G P HM)|exact HK|exact (replacement_scope G P n v HM HV)| |exact HI|exact HO].
 exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ WeakTarget [Succ n;t;d;u]
 (source_to_sub G P HM) (source_to_sub G P HM) (source_model G P HM) (substitution_model G P HM)
 (source_normalized G P HM) (substitution_normalized G P HM) HF). Defined.


End ArithmeticHeadSubstitutionOperations.
