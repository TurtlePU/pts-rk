(** Bounded offset-valid replacements remain valid under the actual original binder Shift. Construct the next offset witness, prove its scope, and identify it with the supplied Shift output by original functionality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadSubstitutionSetup ArithmeticHeadReplacementSyntax ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionNodes ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftTotality ArithmeticOffsetShiftOutputSyntax ArithmeticShiftFunctionality.
Module ArithmeticHeadReplacementSuccessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHeadSubstitutionSetup.ArithmeticHeadSubstitutionSetup ArithmeticHeadReplacementSyntax.ArithmeticHeadReplacementSyntax.
Definition with_next G P n v n0 w d v1 z (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HP:derives G (point P n v n0 w d)) (HF:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;v;v1]))
 (HZ:derives G (offset P (Succ d) w z)) : derives G (valid P (Succ n) v1).
Proof.
 pose proof (and_left _ _ _ HP) as HB.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as HR.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HD.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HS.
 pose proof (ArithmeticRawSubstitutionStatic.ready G (raw P) n0 w (raw_static G P HM) HB) as HQ.
 pose proof (ArithmeticRawSubstitutionNodes.target_shift G (ArithmeticRawSubstitutionStatic.specialize (raw P) n0 w) d v z HQ HR HZ) as HT.
 pose proof (ArithmeticShiftFunctionality.shift_unique G (sub_bound P) (sub_table P) Zero v z v1 (substitution_model G P HM) HT HF) as HE.
 pose proof (ArithmeticRawSubstitutionNodes.successor_scope G (ArithmeticRawSubstitutionStatic.specialize (raw P) n0 w) n d v z HQ HN HS HR HZ) as Hscope.
 eapply (introduce G P (Succ n) v1 n0 w (Succ d));[exact HM|exact HB| |apply successor_monotone;exact HD|].
 - eapply transport;[|exact HZ]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]].
 - eapply transport;[|exact Hscope]. split;[apply eq_reflexivity|split;[exact HE|exact tt]]. Defined.
Definition from_point G P n v n0 w d v1 (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HP:derives G (point P n v n0 w d)) (HF:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;v;v1])) : derives G (valid P (Succ n) v1).
Proof.
 pose proof (ArithmeticRawSubstitutionStatic.coherence_conditions G (raw P) (raw_static G P HM)) as HC.
 assert (HD:derives G (Le (Succ d) (raw_source_bound P))).
 { eapply transitive;[apply successor_monotone;eapply and_left;eapply and_right;eapply and_right;exact HP|exact HN]. }
 pose proof (ArithmeticOffsetShiftTotality.shift_total G (raw_source_bound P) (raw_source_table P) (raw_offset_bound P) (raw_offset_syntax P) (raw_offset_table P) (Succ d) n0 Zero w
 (raw_source_model G P HM) (ArithmeticOffsetShiftCoherenceSetup.original_model G (ArithmeticRawSubstitutionSetup.coherence (raw P)) HC)
 (ArithmeticOffsetShiftCoherenceSetup.offset_model G (ArithmeticRawSubstitutionSetup.coherence (raw P)) HC)
 (ArithmeticRawSubstitutionStatic.offset_capacity G (raw P) (raw_static G P HM)) HD (ArithmeticOrderDeductions.zero G n0) (and_left _ _ _ HP)) as D.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HN) as PN.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite point_rename in PP.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 unfold ArithmeticOffsetShiftOutputSyntax.certificate in D;eapply ex_elim;[exact D|].
 unfold shift_formula;rewrite valid_rename;cbn [rename_term].
 eapply (with_next _ (rename_parameters Datatypes.S P));[apply under;exact PM|apply under;exact PN|apply under;exact PP|apply under;exact PF|eapply and_right;eapply and_right;apply here]. Defined.
Definition successor G P n v v1 (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HV:derives G (valid P n v)) (HF:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;v;v1])) : derives G (valid P (Succ n) v1).
Proof.
 pose proof (push 3 (raw_offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (raw_offset_bound P) G _ HN) as PN;unfold raise in PN.
 pose proof (push 3 (raw_offset_bound P) G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite valid_rename;cbn [rename_term].
 eapply (from_point _ (up_parameters 3 P));[apply under;exact PM|apply under;exact PN|apply here|apply under;exact PF]. Defined.

End ArithmeticHeadReplacementSuccessor.
