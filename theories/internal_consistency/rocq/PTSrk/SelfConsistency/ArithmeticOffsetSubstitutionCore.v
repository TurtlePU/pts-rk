(** The numerical offset successor: derive original scopes, compact the previous substitution to the fixed model, and reuse checked one-insertion transport. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherence ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionCompaction ArithmeticSubstitutionTransport.
Module ArithmeticOffsetSubstitutionCore.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCarrier.ArithmeticOffsetSubstitutionCarrier.

Definition zero_value G P j k u t s v h x (HM:derives G (conditions P))
 (HO:derives G (fact (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s]))
 (HV:derives G (offset P k Zero u v)) (HH:derives G (offset P (Succ k) Zero t h))
 (HT:derives G (offset P k Zero s x)) : derives G (output P j v h x).
Proof.
 eapply ArithmeticFactTransport.transport;[|exact (source_fact G P Substitute [j;u;t;s] HM HO)].
 split;[apply eq_reflexivity|split;[|split;[|split;[|exact tt]]]];apply symmetry;
 [exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P) k u v (coherence_conditions G P HM) HV)
 |exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P) (Succ k) t h (coherence_conditions G P HM) HH)
 |exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P) k s x (coherence_conditions G P HM) HT)]. Defined.
Definition advance G P n j k u t s d v h x v1 h1 x1 (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P))) (HJ:derives G (Le j k)) (HK:derives G (Le k n))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (HP:derives G (output P j v h x))
 (HV:derives G (offset P k d u v)) (HH:derives G (offset P (Succ k) d t h)) (HT:derives G (offset P k d s x))
 (HV1:derives G (offset P k (Succ d) u v1)) (HH1:derives G (offset P (Succ k) (Succ d) t h1)) (HT1:derives G (offset P k (Succ d) s x1)) :
 derives G (output P j v1 h1 x1).
Proof.
 pose proof (offset_scope G P n k d u v HM HD HK SU HV) as SV.
 pose proof (body_scope G P n k d t h HM HD HK ST HH) as SH.
 pose proof (ArithmeticRawSubstitutionStatic.ready G (raw P) (Add n d) v (raw_static G P HM) SV) as MQ.
 assert (KD:derives G (Le k (Add n d))) by (eapply transitive;[exact HK|apply extend_right]).
 assert (JD:derives G (Le j (Add n d))) by (eapply transitive;[exact HJ|exact KD]).
 pose proof (ArithmeticRawSubstitutionCompaction.compact G (ArithmeticRawSubstitutionStatic.specialize (raw P) (Add n d) v)
 (target_bound P) (target_table P) j h x MQ (target_model G P HM) JD SH HP) as HQ.
 pose proof (and_right _ _ _ HQ) as HC.
 exact (ArithmeticSubstitutionTransport.substitute_transport G (compact_bound P) (compact_table P)
 (scope_bound P) (scope_table P) (shift_bound P) (shift_table P) (target_bound P) (target_table P)
 (Add n d) j k v v1 h x x1 h1 (compact_model G P HM) (scope_model G P HM) (shift_model G P HM) (target_model G P HM)
 (scope_capacity G P HM) (shift_capacity G P HM) (target_capacity G P HM) HJ KD
 (compact_fact G P Scope [Succ (Add n d);h] HM SH) (scope_fact G P Scope [Add n d;v] HM SV)
 (shift_fact G P Shift [k;v;v1] HM (ArithmeticOffsetShiftCoherence.adjacent G (coherence P) k d u v v1 (coherence_conditions G P HM) HV HV1)) HC
 (shift_fact G P Shift [k;x;x1] HM (ArithmeticOffsetShiftCoherence.adjacent G (coherence P) k d s x x1 (coherence_conditions G P HM) HT HT1))
 (shift_fact G P Shift [Succ k;h;h1] HM (ArithmeticOffsetShiftCoherence.adjacent G (coherence P) (Succ k) d t h h1 (coherence_conditions G P HM) HH HH1))). Defined.

End ArithmeticOffsetSubstitutionCore.
