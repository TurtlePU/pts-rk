(** Original counted Head, Standard and offset facts survive finite-model enlargement with the same endpoints and count. All inclusions are deductions from actual least models and existing external-table inclusion; no reduction premise is strengthened. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticOffsetShiftProgram ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticRelativeHornSyntax ArithmeticPositiveClosureSyntax ArithmeticPositiveMonotonicity ArithmeticFiniteComprehension.
Module ArithmeticCountedModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.

Definition relative_fact G P V R m T W S p U op xs
 (HV:derives G (Le V W)) (HB:derives G (Le m p)) (HI:derives G (included R S m))
 (HS:derives G (least (operator P (shift_term V) (shift_term R) (shift_term m)) T (Succ V)))
 (HT:derives G (least (operator P (shift_term W) (shift_term S) (shift_term p)) U (Succ W)))
 (HF:derives G (fact T (Succ V) op xs)) : derives G (fact U (Succ W) op xs).
Proof.
 apply and_intro;[eapply transitive;[eapply and_left;exact HF|apply successor_monotone;exact HV]|].
 eapply use_included;[exact (ArithmeticRelativeModelCarrier.included_models G P V W R m S p T U HV HB HI HS HT)|
 eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition head G V H N T W K M U n t j u
 (HV:derives G (Le V W)) (HN:derives G (Le N M))
 (HI:derives G (included T U (Succ N)))
 (HS:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HT:derives G (ArithmeticHeadPathProgram.model W U (Succ M) K))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) : derives G (ArithmeticHeadPathProgram.fact W K n t j u).
Proof. eapply relative_fact;[exact HV|apply successor_monotone;exact HN|exact HI|exact HS|exact HT|exact HF]. Defined.
Definition standard G V D P H W E Q K n t j u
 (HV:derives G (Le V W)) (HP:derives G (Le P Q))
 (HI:derives G (included H K (Succ P)))
 (HS:derives G (ArithmeticStandardProgram.model V H (Succ P) D))
 (HT:derives G (ArithmeticStandardProgram.model W K (Succ Q) E))
 (HF:derives G (ArithmeticStandardProgram.fact V D n t j u)) : derives G (ArithmeticStandardProgram.fact W E n t j u).
Proof. eapply relative_fact;[exact HV|apply successor_monotone;exact HP|exact HI|exact HS|exact HT|exact HF]. Defined.
Definition offset G V R T W S U k d t u (HV:derives G (Le V W))
 (MR:derives G (model V R (Succ V))) (MS:derives G (model W S (Succ W)))
 (MT:derives G (ArithmeticOffsetShiftProgram.model V R (Succ V) T (Succ V)))
 (MU:derives G (ArithmeticOffsetShiftProgram.model W S (Succ W) U (Succ W)))
 (HF:derives G (ArithmeticOffsetShiftProgram.fact T (Succ V) k d t u)) : derives G (ArithmeticOffsetShiftProgram.fact U (Succ W) k d t u).
Proof.
 eapply relative_fact;[exact HV|apply successor_monotone;exact HV|
 exact (ArithmeticModelCarrier.original_included G V W R S HV MR MS)|exact MT|exact MU|exact HF].
Defined.

End ArithmeticCountedModelCarrier.
