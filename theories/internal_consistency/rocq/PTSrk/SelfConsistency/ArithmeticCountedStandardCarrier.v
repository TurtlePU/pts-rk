(** Construct intermediate substitutions from derived original scope and raw totality. Export exact-count substituted head prefixes into the fixed common model; no intermediate substitution is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedSubstitutionModels ArithmeticCountedReplacementOperations ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionOperations ArithmeticHeadReplacementSyntax ArithmeticHeadSubstitution ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticReadbackScopeBounds ArithmeticHeadPathProgram.
Module ArithmeticCountedStandardCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax.

Definition from_scope G Q n k v t
 (HM:derives G (ArithmeticHeadSubstitutionSetup.conditions Q)) (HK:derives G (Le k n))
 (HV:derives G (ArithmeticHeadReplacementSyntax.valid Q n v))
 (HS:derives G (fact (ArithmeticHeadSubstitutionSetup.raw_source_table Q) (Succ (ArithmeticHeadSubstitutionSetup.raw_source_bound Q)) Scope [Succ n;t])) :
 derives G (ArithmeticHeadSubstitutionOperations.intermediate Q k v t).
Proof.
 pose proof (push 3 (ArithmeticHeadSubstitutionSetup.raw_offset_bound Q) G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHeadSubstitutionSetup.conditions_rename in PM.
 pose proof (push 3 (ArithmeticHeadSubstitutionSetup.raw_offset_bound Q) G _ HK) as PK;unfold raise in PK.
 pose proof (push 3 (ArithmeticHeadSubstitutionSetup.raw_offset_bound Q) G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 unfold ArithmeticHeadReplacementSyntax.valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticHeadSubstitutionOperations.intermediate_rename.
 eapply (ArithmeticHeadSubstitutionOperations.from_point _ (ArithmeticHeadSubstitutionSetup.up_parameters 3 Q));
 [apply under;exact PM|apply under;exact PK|apply here|apply under;exact PS].
Defined.
Definition intermediate P k u t:=ArithmeticHeadSubstitutionOperations.intermediate (head_setup P) k u t.
Lemma intermediate_rename P k u t f : rename_formula f (intermediate P k u t)=intermediate (rename_parameters f P) (rename_term f k) (rename_term f u) (rename_term f t).
Proof. unfold intermediate;rewrite ArithmeticHeadSubstitutionOperations.intermediate_rename,head_setup_rename;reflexivity. Qed.
Definition new_substitution G P n k u v l t (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HV:derives G (replacement P n u v l)) (HS:derives G (scope P n t)) : derives G (intermediate P k u t).
Proof. exact (from_scope G (head_setup P) n k u t (head_conditions G P HM) HK
 (ArithmeticCountedReplacementOperations.head_left G P n u v l HM HV) HS). Defined.
Definition head_transport G P n k u v l t h s a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HV:derives G (replacement P n u v l))
 (HF:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) (Succ n) t h s))
 (HI:derives G (substituted P k u t a)) (HO:derives G (substituted P k u s b)) :
 derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n a h b).
Proof.
 apply (ArithmeticCountedSubstitutionModels.head_export G P n a h b HM).
 exact (ArithmeticHeadSubstitution.transport G (head_setup P) (old_path_bound P) (old_path_table P)
 (substitution_path_bound P) (substitution_path_table P) h n k u t s a b
 (head_conditions G P HM) (source_path G P HM) (substitution_path G P HM) (head_capacity G P HM) HK
 (ArithmeticCountedReplacementOperations.head_left G P n u v l HM HV) HF HI HO).
Defined.
Definition intermediate_scope G P q n t h a b i j x y (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) (Succ n) t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x)) (HB:derives G (source P (next q n) b j y))
 (HS:derives G (scope P n (binary (tag q) x y))) : derives G (scope P n (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q (raw_source_bound P) (raw_source_table P) (Succ n) x y
 (ArithmeticCountedSubstitutionModels.raw_source_model G P HM) HS) as C.
 eapply ArithmeticScopeConstructors.node;[exact (ArithmeticCountedSubstitutionModels.raw_source_model G P HM)| | |].
 - exact (ArithmeticCountedSubstitutionModels.source_scope G P (Succ n) a i x HM HA (and_left _ _ _ C)).
 - destruct q;exact (ArithmeticCountedSubstitutionModels.source_scope G P _ b j y HM HB (and_right _ _ _ C)).
 - eapply ArithmeticReadbackScopeBounds.field_head;[exact (path_scope_capacity G P HM)|apply reflects|apply reflects];
   first [exact (field_bound G (old_path_table P) (Succ (old_path_bound P)) Context [Succ n;t;h;binary (tag q) a b] 0 HP)
   |exact (field_bound G (old_path_table P) (Succ (old_path_bound P)) Context [Succ n;t;h;binary (tag q) a b] 3 HP)].
Defined.

End ArithmeticCountedStandardCarrier.
