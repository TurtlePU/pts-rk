(** Closed EA bounded construction of the ORIGINAL Substitute relation at every cutoff. All source cases and lifted binder replacements are constructed; no substitution-totality premise is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier ArithmeticRawSubstitutionSteps ArithmeticHornCases ArithmeticScopeConstructors ArithmeticOffsetShiftBridge ArithmeticModelCarrier.
Module ArithmeticRawSubstitutionTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier.ArithmeticRawSubstitutionCarrier ArithmeticRawSubstitutionSteps.ArithmeticRawSubstitutionSteps ArithmeticHornCases.ArithmeticHornCases.
Definition point_step G P t n k d v (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HK:derives G (Le k n)) (HD:derives G (Le d n)) (HS:derives G (source P n t)) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v)) : derives G (certificate P n k v t).
Proof.
 eapply checker;[|exact (source_model G P HM)|eapply and_left;exact HS|eapply and_right;exact HS].
 change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application] G (source_bound P) (source_table P) (Succ (source_bound P)) (invoke Scope [Succ n;t]) (certificate P n k v t)).
 split;[exact (leaf_step G false P n k d v t HM HK HS HV HR)|].
 split;[exact (leaf_step G true P n k d v t HM HK HS HV HR)|].
 split;[exact (node_step G PiNode P n k d v t HM HP HK HD HS HV HR)|].
 split;[exact (node_step G LamNode P n k d v t HM HP HK HD HS HV HR)|].
 split;[exact (node_step G AppNode P n k d v t HM HP HK HD HS HV HR)|exact tt]. Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 4 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (offset_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition all_total G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here. Defined.
Definition at_offset G P t n k d v (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le d n))
 (HS:derives G (source P n t)) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v)) : derives G (certificate P n k v t).
Proof. pose proof (all_elim G _ t (all_total G P HM)) as H;rewrite property_inst in H;exact (use_at G P t n k d v HM H HK HD HS HV HR). Defined.
Definition substitute_total G P k t (HM:derives G (conditions P)) (HK:derives G (Le k (replacement_context P)))
 (HS:derives G (source P (replacement_context P) t)) : derives G (certificate P (replacement_context P) k (replacement P) t).
Proof.
 eapply at_offset;[exact HM|exact HK|apply ArithmeticOrderDeductions.zero|exact HS| |].
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [replacement_context P;replacement P] (source_to_scope G P HM) (source_model G P HM) (scope_model G P HM) (replacement_scope G P HM)).
 - exact (ArithmeticOffsetShiftBridge.zero_fact G (coherence P) (source_bound P) (source_table P) (replacement_context P) Zero (replacement P) (coherence_conditions G P HM) (source_model G P HM) (offset_capacity G P HM) (ArithmeticOrderDeductions.zero _ _) (replacement_scope G P HM)). Defined.

End ArithmeticRawSubstitutionTotality.
