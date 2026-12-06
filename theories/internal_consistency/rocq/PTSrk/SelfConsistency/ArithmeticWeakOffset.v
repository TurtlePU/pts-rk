(** Actual bounded EA source-code induction transports every original weak step through a bounded offset, preserving its literal descriptor and annotations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier ArithmeticWeakOffsetBetaStep ArithmeticWeakOffsetFunctionStep ArithmeticNormalizedFacts ArithmeticRelativeHornCases ArithmeticNormalizedProgram.
Module ArithmeticWeakOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier.ArithmeticWeakOffsetCarrier.
Definition point_step G P t n k e d u a b (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HK:derives G (Le k n)) (HV:derives G (Le e (src_bound P))) (HS:derives G (source P n t d u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) : derives G (output P (Add n e) a d b).
Proof.
 pose proof (root_bound G P n k e t d u a b HM HV HS HI HO) as HW.
 eapply ArithmeticNormalizedFacts.cases;[|exact (source_auxiliary G P HM)|exact HS].
 split;[exact (ArithmeticWeakOffsetBetaStep.beta_step G P n k e t d u a b HM HK HV HI HO HW)|].
 split;[exact (ArithmeticWeakOffsetFunctionStep.function_step G P n k e t d u a b HM HP HK HV HI HO HW)|exact tt]. Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 7 (Add (src_bound P) (offset_bound P)) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (Add (src_bound P) (offset_bound P)) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition all_transport G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here. Defined.
Definition offset_transport G P n k e t d u a b (HM:derives G (conditions P))
 (HK:derives G (Le k n)) (HV:derives G (Le e (src_bound P))) (HS:derives G (source P n t d u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) : derives G (output P (Add n e) a d b).
Proof.
 pose proof (all_elim G _ t (all_transport G P HM)) as HP;rewrite property_inst in HP.
 exact (use_at G P t n k e d u a b HP HK HV HS HI HO). Defined.
Definition universal P : derives [] (Imp (conditions P) (All (property P))).
Proof. apply imp_intro,all_transport,here. Defined.


End ArithmeticWeakOffset.
