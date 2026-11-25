(** Offset scope, beta substitution, scoped uniqueness and model bounds for original weak reduction transport. All target scopes and substitutions are conclusions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetSubstitution ArithmeticOffsetScopedFunctionality ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticStructuralCallBounds.
Module ArithmeticWeakOffsetCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax.

Definition source_offset_bound G P (HM:derives G (conditions P)) : derives G (Le (src_bound P) (offset_bound P)).
Proof. exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset G (substitution_setup P) (substitution_conditions G P HM)). Defined.
Definition source_target_bound G P (HM:derives G (conditions P)) : derives G (Le (src_bound P) (out_bound P)).
Proof. exact (ArithmeticOffsetSubstitutionCarrier.source_to_target G (substitution_setup P) (substitution_conditions G P HM)). Defined.
Definition source_auxiliary_bound G P (HM:derives G (conditions P)) : derives G (Le (src_bound P) (out_aux_bound P)).
Proof. eapply transitive;[apply extend_right|exact (auxiliary_capacity G P HM)]. Defined.
Definition auxiliary_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) : derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot op) xs).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs (source_auxiliary_bound G P HM) (source_target_bound G P HM) (source_original G P HM) (target_original G P HM) (source_auxiliary G P HM) (target_auxiliary G P HM) HF). Defined.
Definition scope G P n k e t u (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;t])) (HF:derives G (shifted P k e t u)) :
 derives G (fact (out_original P) (Succ (out_bound P)) Scope [Add n e;u]).
Proof.
 pose (Q:=substitution_setup P);pose proof (substitution_conditions G P HM) as MQ.
 eapply ArithmeticModelCarrier.original_fact;[|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model G Q MQ)|exact (target_original G P HM)|].
 - eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.raw_to_shift G Q MQ)|exact (ArithmeticOffsetSubstitutionCarrier.shift_to_target G Q MQ)].
 - exact (ArithmeticOffsetSubstitutionCarrier.offset_scope G Q n k e t u MQ HD HK HS HF). Defined.
Definition body_scope G P n k e t u (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [Succ n;t])) (HF:derives G (shifted P (Succ k) e t u)) :
 derives G (fact (out_original P) (Succ (out_bound P)) Scope [Succ (Add n e);u]).
Proof. eapply two_equal;[apply left_successor|apply eq_reflexivity|]. exact (scope G P (Succ n) (Succ k) e t u HM (successor_monotone G k n HK) HD HS HF). Defined.
Definition substitute G P n k e u t s v h x (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (SU:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
 (ST:derives G (fact (src_original P) (Succ (src_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;s]))
 (HO:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;u;t;s]))
 (HV:derives G (shifted P k e u v)) (HH:derives G (shifted P (Succ k) e t h)) (HT:derives G (shifted P k e s x)) :
 derives G (fact (out_original P) (Succ (out_bound P)) Substitute [Zero;v;h;x]).
Proof. exact (ArithmeticOffsetSubstitution.substitute_transport G (substitution_setup P) n Zero k u t s e v h x
 (substitution_conditions G P HM) (ArithmeticOrderDeductions.zero G k) HK SU ST SS HO HD HV HH HT). Defined.
Definition unique G P n k e t u v (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;t]))
 (HU:derives G (shifted P k e t u)) (HV:derives G (shifted P k e t v)) : derives G (Eq u v).
Proof. exact (ArithmeticOffsetScopedFunctionality.unique G (substitution_setup P) n k e t u v (substitution_conditions G P HM) HD HK HS HU HV). Defined.
Definition root_bound G P n k e t d u a b (HM:derives G (conditions P)) (HD:derives G (Le e (src_bound P)))
 (HS:derives G (source P n t d u)) (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) :
 derives G (Le (query WeakTarget [Add n e;a;d;b]) (out_aux_bound P)).
Proof.
 eapply transitive;[|exact (auxiliary_capacity G P HM)]. eapply transitive;[|apply extend_left].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]]].
 - apply ArithmeticAdditionOrder.monotone.
   + eapply transitive;[apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;d;u] 0 HS)|exact (source_offset_bound G P HM)].
   + eapply transitive;[exact HD|exact (source_offset_bound G P HM)].
 - apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;e;t;a] 3 HI).
 - eapply transitive;[apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;d;u] 2 HS)|exact (source_offset_bound G P HM)].
 - apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;e;u;b] 3 HO). Defined.

End ArithmeticWeakOffsetCarrier.
