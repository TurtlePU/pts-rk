(** Original and relative model transport, actual substitution scope preservation, and literal target-head bounds for weak substitution. Every bound comes from supplied source facts or the constructed interchange capacities. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticStructuralCallBounds.
Module ArithmeticWeakSubstitutionCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakSubstitutionSetup.ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax.ArithmeticWeakSubstitutionSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition source_target_bound G P (HM:derives G (conditions P)) : derives G (Le (src_bound P) (out_bound P)).
Proof. exact (ArithmeticSubstitutionInterchangeCarrier.source_to_output G (interchange_setup P) (interchange_conditions G P HM)). Defined.
Definition source_auxiliary_bound G P (HM:derives G (conditions P)) : derives G (Le (src_bound P) (out_aux_bound P)).
Proof. eapply transitive;[apply extend_right|exact (auxiliary_capacity G P HM)]. Defined.
Definition scope_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (src_bound P)) (out_bound P)).
Proof.
 pose proof (interchange_conditions G P HM) as H.
 eapply transitive;[exact (ArithmeticSubstitutionInterchangeSetup.input_capacity G (interchange_setup P) H)|].
 eapply transitive;[exact (ArithmeticSubstitutionInterchangeCarrier.input_to_compact G (interchange_setup P) H)|].
 eapply transitive;[exact (ArithmeticSubstitutionInterchangeCarrier.compact_to_lift G (interchange_setup P) H)|exact (ArithmeticSubstitutionInterchangeCarrier.lift_to_output G (interchange_setup P) H)]. Defined.
Definition original_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) : derives G (fact (out_original P) (Succ (out_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_target_bound G P HM) (source_original G P HM) (target_original G P HM) HF). Defined.
Definition auxiliary_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) : derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot op) xs).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs (source_auxiliary_bound G P HM) (source_target_bound G P HM) (source_original G P HM) (target_original G P HM) (source_auxiliary G P HM) (target_auxiliary G P HM) HF). Defined.
Definition scope_with G P n k v t a (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HV:derives G (fact (out_original P) (Succ (out_bound P)) Scope [n;v]))
 (HS:derives G (scoped P (Succ n) t)) (HI:derives G (substituted P k v t a)) : derives G (fact (out_original P) (Succ (out_bound P)) Scope [n;a]).
Proof. exact (ArithmeticSubstitutionScope.scope_substitute G _ _ _ _ n k v t a (scope_capacity G P HM) (source_original G P HM) (target_original G P HM) HK HS HV HI). Defined.
Definition scope G P n k v t a (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HV:derives G (scoped P n v)) (HS:derives G (scoped P (Succ n) t)) (HI:derives G (substituted P k v t a)) : derives G (fact (out_original P) (Succ (out_bound P)) Scope [n;a]).
Proof. exact (scope_with G P n k v t a HM HK (original_fact G P Scope [n;v] HM HV) HS HI). Defined.
Definition lifted_scope G P n v vb (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (src_bound P)))
 (HV:derives G (scoped P n v)) (HF:derives G (fact (src_original P) (Succ (src_bound P)) Shift [Zero;v;vb])) : derives G (fact (out_original P) (Succ (out_bound P)) Scope [Succ n;vb]).
Proof. exact (ArithmeticScopeCarrier.lift_scope G _ _ _ _ n Zero v vb (scope_capacity G P HM) (source_original G P HM) (target_original G P HM) HN (original_fact G P Scope [n;v] HM HV) HF). Defined.
Definition root_bound G P n k v t d u a b (HM:derives G (conditions P))
 (HS:derives G (source P n t d u)) (HI:derives G (substituted P k v t a)) (HO:derives G (substituted P k v u b)) : derives G (Le (query WeakTarget [n;a;d;b]) (out_aux_bound P)).
Proof.
 eapply transitive;[|exact (auxiliary_capacity G P HM)]. eapply transitive;[|apply extend_left].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]]].
 - apply forget_successor,reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [Succ n;t;d;u] 0 HS).
 - apply reflects;exact (field_bound G (src_original P) (Succ (src_bound P)) Substitute [k;v;t;a] 3 HI).
 - apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [Succ n;t;d;u] 2 HS).
 - apply reflects;exact (field_bound G (src_original P) (Succ (src_bound P)) Substitute [k;v;u;b] 3 HO). Defined.

End ArithmeticWeakSubstitutionCarrier.
