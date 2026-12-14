(** Fixed carriers for numerical offset/substitution transport. The offset completion model is definitionally the raw source model; compaction returns each induction result to the same insertion source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticScopeCarrier ArithmeticSubstitutionTransportCarrier.
Module ArithmeticOffsetSubstitutionSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=OffsetSubstitutionParameters {
 coherence:ArithmeticOffsetShiftCoherenceSetup.parameters;
 source_bound:term;
 source_table:term;
 compact_offset_bound:term;
 compact_offset_syntax:term;
 compact_offset_table:term;
 compact_shift_bound:term;
 compact_shift_table:term;
 compact_scope_bound:term;
 compact_scope_table:term;
 compact_bound:term;
 compact_table:term;
 scope_bound:term;
 scope_table:term;
 shift_bound:term;
 shift_table:term;
 target_bound:term;
 target_table:term
}.
Definition map_parameters (f:term->term) P:=OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.map_parameters f (coherence P)) (f (source_bound P)) (f (source_table P)) (f (compact_offset_bound P)) (f (compact_offset_syntax P)) (f (compact_offset_table P)) (f (compact_shift_bound P)) (f (compact_shift_table P)) (f (compact_scope_bound P)) (f (compact_scope_table P)) (f (compact_bound P)) (f (compact_table P)) (f (scope_bound P)) (f (scope_table P)) (f (shift_bound P)) (f (shift_table P)) (f (target_bound P)) (f (target_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [coherence source_bound source_table compact_offset_bound compact_offset_syntax compact_offset_table compact_shift_bound compact_shift_table compact_scope_bound compact_scope_table compact_bound compact_table scope_bound scope_table shift_bound shift_table target_bound target_table];rewrite (ArithmeticOffsetShiftCoherenceSetup.map_parameters_ext _ f g H);repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [coherence source_bound source_table compact_offset_bound compact_offset_syntax compact_offset_table compact_shift_bound compact_shift_table compact_scope_bound compact_scope_table compact_bound compact_table scope_bound scope_table shift_bound shift_table target_bound target_table];rewrite ArithmeticOffsetShiftCoherenceSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [coherence source_bound source_table compact_offset_bound compact_offset_syntax compact_offset_table compact_shift_bound compact_shift_table compact_scope_bound compact_scope_table compact_bound compact_table scope_bound scope_table shift_bound shift_table target_bound target_table];rewrite ArithmeticOffsetShiftCoherenceSetup.map_parameters_identity;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lift_shift. Qed.
Definition offset_bound P:=ArithmeticOffsetShiftCoherenceSetup.offset_bound (coherence P).
Definition offset_syntax P:=ArithmeticOffsetShiftCoherenceSetup.syntax_table (coherence P).
Definition offset_table P:=ArithmeticOffsetShiftCoherenceSetup.offset_table (coherence P).
Definition raw_source_bound P:=ArithmeticOffsetShiftCoherenceSetup.completion_bound (coherence P).
Definition raw_source_table P:=ArithmeticOffsetShiftCoherenceSetup.completion_table (coherence P).
Lemma coherence_rename P f : ArithmeticOffsetShiftCoherenceSetup.rename_parameters f (coherence P)=coherence (rename_parameters f P).
Proof. reflexivity. Qed.
Definition raw P:=ArithmeticRawSubstitutionSetup.RawSubstitutionParameters
 (raw_source_bound P) (raw_source_table P) (compact_offset_bound P) (compact_offset_syntax P) (compact_offset_table P)
 (compact_shift_bound P) (compact_shift_table P) (compact_scope_bound P) (compact_scope_table P) (compact_bound P) (compact_table P) Zero Zero.
Lemma raw_rename P f : ArithmeticRawSubstitutionSetup.rename_parameters f (raw P)=raw (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma raw_subst P f : ArithmeticRawSubstitutionSetup.subst_parameters f (raw P)=raw (subst_parameters f P).
Proof. reflexivity. Qed.
Definition conditions P:=And (model (source_bound P) (source_table P) (Succ (source_bound P))) (And (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence P)) (And (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (offset_bound P)) (And (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (raw_source_bound P)) (And (ArithmeticRawSubstitutionStatic.static (raw P)) (And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (And (model (shift_bound P) (shift_table P) (Succ (shift_bound P))) (And (model (target_bound P) (target_table P) (Succ (target_bound P))) (And (Le (ArithmeticScopeCarrier.scope_limit (compact_bound P)) (scope_bound P)) (And (Le (ArithmeticShiftEnvelopes.limit (scope_bound P)) (shift_bound P)) (Le (ArithmeticSubstitutionTransportCarrier.limit (shift_bound P)) (target_bound P))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof.
 lazymatch goal with |- _ = ?rhs => change ((And (rename_formula f (model (source_bound P) (source_table P) (Succ (source_bound P)))) (And (rename_formula f (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence P))) (And (rename_formula f (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (offset_bound P))) (And (rename_formula f (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (raw_source_bound P))) (And (rename_formula f (ArithmeticRawSubstitutionStatic.static (raw P))) (And (rename_formula f (model (scope_bound P) (scope_table P) (Succ (scope_bound P)))) (And (rename_formula f (model (shift_bound P) (shift_table P) (Succ (shift_bound P)))) (And (rename_formula f (model (target_bound P) (target_table P) (Succ (target_bound P)))) (And (rename_formula f (Le (ArithmeticScopeCarrier.scope_limit (compact_bound P)) (scope_bound P))) (And (rename_formula f (Le (ArithmeticShiftEnvelopes.limit (scope_bound P)) (shift_bound P))) (rename_formula f (Le (ArithmeticSubstitutionTransportCarrier.limit (shift_bound P)) (target_bound P))))))))))))) = rhs) end.
 rewrite !model_rename,ArithmeticOffsetShiftCoherenceSetup.conditions_rename,coherence_rename,ArithmeticRawSubstitutionStatic.static_rename,raw_rename;cbn [rename_formula];rewrite ArithmeticOffsetShiftEnvelopes.limit_rename,ArithmeticOffsetScopeOperations.limit_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticShiftEnvelopes.limit_rename,ArithmeticSubstitutionTransportCarrier.limit_rename;reflexivity. Qed.
Definition source_model G P (H:derives G (conditions P)) : derives G (model (source_bound P) (source_table P) (Succ (source_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition coherence_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ H)). Defined.
Definition offset_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (offset_bound P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition offset_scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (raw_source_bound P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))). Defined.
Definition raw_static G P (H:derives G (conditions P)) : derives G (ArithmeticRawSubstitutionStatic.static (raw P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))))). Defined.
Definition scope_model G P (H:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))))). Defined.
Definition shift_model G P (H:derives G (conditions P)) : derives G (model (shift_bound P) (shift_table P) (Succ (shift_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))))))). Defined.
Definition target_model G P (H:derives G (conditions P)) : derives G (model (target_bound P) (target_table P) (Succ (target_bound P))).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))))))). Defined.
Definition scope_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (compact_bound P)) (scope_bound P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))))))))). Defined.
Definition shift_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticShiftEnvelopes.limit (scope_bound P)) (shift_bound P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))))))))). Defined.
Definition target_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit (shift_bound P)) (target_bound P)).
Proof. exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))))))))). Defined.
Definition raw_source_model G P (HM:derives G (conditions P)) : derives G (model (raw_source_bound P) (raw_source_table P) (Succ (raw_source_bound P))).
Proof. exact (ArithmeticOffsetShiftCoherenceSetup.completion_model G (coherence P) (coherence_conditions G P HM)). Defined.
Definition compact_model G P (HM:derives G (conditions P)) : derives G (model (compact_bound P) (compact_table P) (Succ (compact_bound P))).
Proof. exact (ArithmeticRawSubstitutionStatic.target_model G (raw P) (raw_static G P HM)). Defined.

End ArithmeticOffsetSubstitutionSetup.
