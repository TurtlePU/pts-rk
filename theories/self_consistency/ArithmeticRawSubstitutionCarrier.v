(** All raw-substitution queries fit fixed supplied models. Original scopes derive serialization guards and the bounds needed for bounded induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier ArithmeticSerializationBounds ArithmeticSerializationCarrier ArithmeticScopeSerialization ArithmeticModelCarrier.
Module ArithmeticRawSubstitutionCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Definition source_to_offset G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (offset_bound P)).
Proof. eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|exact (offset_capacity G P HM)]. Defined.
Definition offset_to_scope G P (HM:derives G (conditions P)) : derives G (Le (offset_bound P) (scope_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (scope_capacity G P HM)). Defined.
Definition scope_to_target G P (HM:derives G (conditions P)) : derives G (Le (scope_bound P) (target_bound P)).
Proof. eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|exact (serialization_capacity G P HM)]. Defined.
Definition source_to_scope G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (scope_bound P)).
Proof. eapply transitive;[exact (source_to_offset G P HM)|exact (offset_to_scope G P HM)]. Defined.
Definition source_to_target G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (target_bound P)).
Proof. eapply transitive;[exact (source_to_scope G P HM)|exact (scope_to_target G P HM)]. Defined.
Definition original_fact G P op xs (HM:derives G (conditions P)) (HF:derives G (fact (source_table P) (Succ (source_bound P)) op xs)) : derives G (fact (target_table P) (Succ (target_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_to_target G P HM) (source_model G P HM) (target_model G P HM) HF). Defined.
Definition source_context G P n t (HF:derives G (source P n t)) : derives G (Le (Succ n) (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Scope [Succ n;t] 0 HF). Defined.
Definition source_term G P n t (HF:derives G (source P n t)) : derives G (Le t (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Scope [Succ n;t] 1 HF). Defined.
Definition replacement_bound G P d v (HF:derives G (renamed P d v)) : derives G (Le v (offset_bound P)).
Proof. exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G (coherence P) Zero d (replacement P) v 3 HF). Defined.
Definition replacement_code G P n v (HM:derives G (conditions P)) (HV:derives G (scoped P n v)) : derives G (fact (target_table P) (Succ (target_bound P)) Code [v]).
Proof. exact (ArithmeticScopeSerialization.scope_code G _ _ _ _ n v (scope_model G P HM) (target_model G P HM) (serialization_capacity G P HM) HV). Defined.
Definition head_bound G P n k d v t u (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HS:derives G (source P n t)) (HV:derives G (renamed P d v)) (HU:derives G (envelope (power P n t) u)) : derives G (Le (invoke Substitute [k;v;t;u]) (target_bound P)).
Proof.
 pose proof (forget_successor G n (source_bound P) (source_context G P n t HS)) as HN.
 eapply transitive;[|exact (substitution_capacity G P HM)].
 apply ArithmeticRawSubstitutionBounds.call_bound;[eapply transitive;[exact HK|exact HN]|exact (replacement_bound G P d v HV)|exact (source_term G P n t HS)|].
 eapply enlarge;[apply ArithmeticRawSubstitutionBounds.monotone;[exact HN|exact (source_term G P n t HS)]|exact HU]. Defined.
Definition numeric_capacity G P n t i (HM:derives G (conditions P)) (HS:derives G (source P n t)) (HI:derives G (Le i (Succ n))) : derives G (Le (ArithmeticNumericEnvelopes.head_limit i) (target_bound P)).
Proof.
 eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.numeric_limit|].
 - eapply transitive;[eapply transitive;[exact HI|exact (source_context G P n t HS)]|apply extend_right].
 - eapply transitive;[exact (offset_capacity G P HM)|].
   eapply transitive;[exact (offset_to_scope G P HM)|exact (scope_to_target G P HM)]. Defined.
Definition use_at G P t n k d v (HM:derives G (conditions P)) (HP:derives G (at_code P t))
 (HK:derives G (Le k n)) (HD:derives G (Le d n)) (HS:derives G (source P n t)) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v)) : derives G (certificate P n k v t).
Proof.
 pose (f:=fun z=>match z with 0=>v|1=>d|2=>k|_=>n end).
 assert (HN:derives G (Le n (offset_bound P))).
 { eapply transitive;[apply forget_successor;exact (source_context G P n t HS)|exact (source_to_offset G P HM)]. }
 assert (HB:forall z,z<4->derives G (Le (f z) (offset_bound P))).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold f.
 - exact (replacement_bound G P d v HR).
 - eapply transitive;[exact HD|exact HN].
 - eapply transitive;[exact HK|exact HN].
 - exact HN. }
 pose proof (assigned 4 G (offset_bound P) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HD) HS) HV) HR).
Defined.

End ArithmeticRawSubstitutionCarrier.
