(** Assemble literal raw-substitution nodes in fixed models. Adjacent offset facts construct the original binder Shift and preserve replacement scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier ArithmeticSubstitutionConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence ArithmeticScopeCarrier ArithmeticShiftScope ArithmeticModelCarrier.
Module ArithmeticRawSubstitutionNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier.ArithmeticRawSubstitutionCarrier.
Definition values G q P n k d v w a b x y (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (binary (tag q) a b))) (HR:derives G (renamed P d v))
 (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (target_table P) (Succ (target_bound P)) v w))
 (HA:derives G (envelope (power P n a) x)) (HFA:derives G (output P k v a x))
 (HB:derives G (envelope (power P (next q n) b) y)) (HFB:derives G (output P (next q k) w b y)) : derives G (certificate P n k v (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticRawSubstitutionBounds.binary_envelope G (offset_bound P) q n a b x y HA HB) as HU.
 eapply introduce;[exact HU|].
 eapply ArithmeticSubstitutionConstructors.node;[exact (target_model G P HM)|exact HL|exact HFA|exact HFB|].
 exact (head_bound G P n k d v _ _ HM HK HS HR HU). Defined.
Definition with_first G q P n k d v w a b x (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (binary (tag q) a b))) (HR:derives G (renamed P d v))
 (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (target_table P) (Succ (target_bound P)) v w))
 (HA:derives G (envelope (power P n a) x)) (HFA:derives G (output P k v a x))
 (HB:derives G (certificate P (next q n) (next q k) w b)) : derives G (certificate P n k v (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite source_rename,binary_rename in PS.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite renamed_rename in PR.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite ArithmeticSubstitutionBinaryConstructors.link_rename in PL.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite envelope_rename,power_rename in PA.
 pose proof (renaming _ _ Datatypes.S HFA) as PFA;rewrite output_rename in PFA.
 eapply ex_elim;[exact HB|].
 unfold shift_formula;rewrite certificate_rename,binary_rename.
 eapply values;[relax PM|relax PK|relax PS|relax PR|relax PL|relax PA|relax PFA| |].
 - destruct q;cbn [next];eapply and_left;eapply and_right;apply here.
 - destruct q;cbn [next];eapply and_right;eapply and_right;apply here. Defined.
Definition node_total G q P n k d v w a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (binary (tag q) a b))) (HR:derives G (renamed P d v))
 (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (target_table P) (Succ (target_bound P)) v w))
 (HA:derives G (certificate P n k v a)) (HB:derives G (certificate P (next q n) (next q k) w b)) : derives G (certificate P n k v (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite source_rename,binary_rename in PS.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite renamed_rename in PR.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite ArithmeticSubstitutionBinaryConstructors.link_rename in PL.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite certificate_rename,!next_rename in PB.
 eapply ex_elim;[exact HA|].
 unfold shift_formula;rewrite certificate_rename,binary_rename.
 eapply with_first;[relax PM|relax PK|relax PS|relax PR|relax PL|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|relax PB]. Defined.
Definition adjacent_shift G P d v w (HM:derives G (conditions P)) (HV:derives G (renamed P d v)) (HW:derives G (renamed P (Succ d) w)) : derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Zero;v;w]).
Proof. exact (ArithmeticOffsetShiftCoherence.adjacent G (coherence P) Zero d (replacement P) v w (coherence_conditions G P HM) HV HW). Defined.
Definition successor_scope G P n d v w (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (source_bound P)))
 (HS:derives G (scoped P n v)) (HV:derives G (renamed P d v)) (HW:derives G (renamed P (Succ d) w)) : derives G (scoped P (Succ n) w).
Proof.
 eapply ArithmeticShiftScope.scope_shift;[exact (scope_model G P HM)|exact HS| |].
 - eapply ArithmeticModelCarrier.original_fact;[exact (shift_capacity G P HM)|exact (ArithmeticOffsetShiftCoherenceSetup.completion_model G (coherence P) (coherence_conditions G P HM))|exact (scope_model G P HM)|exact (adjacent_shift G P d v w HM HV HW)].
 - eapply ArithmeticScopeCarrier.head_bound;[exact (scope_capacity G P HM)| |exact (replacement_bound G P (Succ d) w HW)].
   eapply transitive;[exact HN|exact (source_to_offset G P HM)]. Defined.
Definition target_shift G P d v w (HM:derives G (conditions P)) (HV:derives G (renamed P d v)) (HW:derives G (renamed P (Succ d) w)) : derives G (fact (target_table P) (Succ (target_bound P)) Shift [Zero;v;w]).
Proof.
 eapply ArithmeticModelCarrier.original_fact;[|exact (ArithmeticOffsetShiftCoherenceSetup.completion_model G (coherence P) (coherence_conditions G P HM))|exact (target_model G P HM)|exact (adjacent_shift G P d v w HM HV HW)].
 eapply transitive;[exact (shift_capacity G P HM)|exact (scope_to_target G P HM)]. Defined.

End ArithmeticRawSubstitutionNodes.
