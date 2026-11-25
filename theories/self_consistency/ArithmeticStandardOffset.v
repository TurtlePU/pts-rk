(** Complete bounded EA deduction of count-preserving Standard offset transport. Target scope supplies all source/intermediate scopes; all models stay fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetSteps ArithmeticStandardProgram.
Module ArithmeticStandardOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetSteps.ArithmeticStandardOffsetSteps.
Definition point_step G P u n k e t j a b (HM:derives G (conditions P))
 (HP:derives G (before (property P) u)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P))) (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u)) (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) :
 derives G (output P n e a j b).
Proof.
 pose proof (root_bound G P n k e t j u a b HM HF HI HO) as HB.
 eapply ArithmeticStandardProgram.cases;[|exact (source_standard G P HM)|exact HF].
 split;[exact (leaf_branch G false P n k e t j u a b HM HK HD HS HI HO HB)|].
 split;[exact (leaf_branch G true P n k e t j u a b HM HK HD HS HI HO HB)|].
 split;[exact (node_branch G PiNode P n k e t j u a b HM HK HD HI HO HB HP HS)|].
 split;[exact (node_branch G LamNode P n k e t j u a b HM HK HD HI HO HB HP HS)|].
 split;[exact (node_branch G AppNode P n k e t j u a b HM HK HD HI HO HB HP HS)|exact tt].
Defined.
Definition at_step G P u (HM:derives G (conditions P))
 (HP:derives G (before (property P) u)) : derives G (at_code P u).
Proof.
 pose proof (push 7 (base P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (base P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 6 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_offsets G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition transport G P n k e t j u a b (HM:derives G (conditions P))
 (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P))) (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u)) (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) :
 derives G (output P n e a j b).
Proof.
 pose proof (all_elim G _ u (all_offsets G P HM)) as D;rewrite property_inst in D.
 exact (use_at G P u n k e t j a b D HK HD HS HF HI HO).
Defined.

End ArithmeticStandardOffset.
