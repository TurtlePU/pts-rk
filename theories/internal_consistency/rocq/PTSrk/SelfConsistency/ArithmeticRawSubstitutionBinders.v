(** Construct every lifted replacement directly from the original base term and its offset. The original Shift link and replacement scope are derived in fixed models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier ArithmeticRawSubstitutionNodes ArithmeticSubstitutionBinaryConstructors ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftTotality ArithmeticOffsetShiftOutputSyntax.
Module ArithmeticRawSubstitutionBinders.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier.ArithmeticRawSubstitutionCarrier ArithmeticRawSubstitutionNodes.ArithmeticRawSubstitutionNodes.
Definition binder_kind (lambda:bool):=if lambda then LamNode else PiNode.
Lemma binder_next lambda n : next (binder_kind lambda) n=Succ n.
Proof. destruct lambda;reflexivity. Qed.
Definition binder_value G lambda P n k d v a b w (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le d n))
 (HS:derives G (source P n (binary (tag (binder_kind lambda)) a b)))
 (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HA:derives G (certificate P n k v a)) (HP:derives G (at_code P b)) (HB:derives G (source P (Succ n) b))
 (HW:derives G (renamed P (Succ d) w)) : derives G (certificate P n k v (binary (tag (binder_kind lambda)) a b)).
Proof.
 eapply node_total;[exact HM|exact HK|exact HS|exact HR| |exact HA|].
 - destruct lambda;exact (target_shift G P d v w HM HR HW).
 - rewrite !binder_next. eapply (use_at G P b (Succ n) (Succ k) (Succ d) w);[exact HM|exact HP|apply successor_monotone;exact HK|apply successor_monotone;exact HD|exact HB| |exact HW].
   exact (successor_scope G P n d v w HM (source_context G P n _ HS) HV HR HW). Defined.
Definition binder G lambda P n k d v a b (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le d n))
 (HS:derives G (source P n (binary (tag (binder_kind lambda)) a b)))
 (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HA:derives G (certificate P n k v a)) (HP:derives G (at_code P b)) (HB:derives G (source P (Succ n) b)) : derives G (certificate P n k v (binary (tag (binder_kind lambda)) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HD) as PD.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite source_rename,binary_rename in PS.
 pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite scoped_rename in PV.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite renamed_rename in PR.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite certificate_rename in PA.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite at_rename in PP.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite source_rename in PB.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G (source_bound P) (source_table P) (offset_bound P) (offset_syntax P) (offset_table P)
 (Succ d) (replacement_context P) Zero (replacement P) (source_model G P HM)
 (ArithmeticOffsetShiftCoherenceSetup.original_model G (coherence P) (coherence_conditions G P HM))
 (ArithmeticOffsetShiftCoherenceSetup.offset_model G (coherence P) (coherence_conditions G P HM))
 (offset_capacity G P HM) (transitive _ _ _ _ (successor_monotone _ _ _ HD) (source_context G P n _ HS)) (ArithmeticOrderDeductions.zero _ _) (replacement_scope G P HM))|].
 unfold shift_formula;rewrite certificate_rename,binary_rename.
 eapply binder_value;[relax PM|relax PK|relax PD|relax PS|relax PV|relax PR|relax PA|relax PP|relax PB|].
 eapply and_right;eapply and_right;apply here. Defined.
Definition node G q P n k d v a b (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le d n))
 (HS:derives G (source P n (binary (tag q) a b))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HA:derives G (certificate P n k v a)) (HP:derives G (at_code P b)) (HB:derives G (source P (next q n) b)) : derives G (certificate P n k v (binary (tag q) a b)).
Proof.
 destruct q.
 - exact (binder G false P n k d v a b HM HK HD HS HV HR HA HP HB).
 - exact (binder G true P n k d v a b HM HK HD HS HV HR HA HP HB).
 - eapply node_total;[exact HM|exact HK|exact HS|exact HR|apply eq_reflexivity|exact HA|].
   exact (use_at G P b n k d v HM HP HK HD HB HV HR). Defined.

End ArithmeticRawSubstitutionBinders.
