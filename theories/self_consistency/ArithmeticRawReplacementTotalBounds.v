(** Reuse the existing elementary substitution envelope for simultaneous raw replacement and original output Scope. Both annotated children use the same proved node bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawSubstitutionBounds ArithmeticExponentLaws.
Module ArithmeticRawReplacementTotalBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition exponent:=ArithmeticRawSubstitutionBounds.exponent.
Definition limit:=ArithmeticRawSubstitutionBounds.limit.
Definition raw_head G B O n E t v
 (HN:derives G (Le n O)) (HE:derives G (Le E O)) (HT:derives G (Le t B))
 (HV:derives G (envelope (exponent O B B) v)) :
 derives G (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;v]) (limit B O)).
Proof.
 apply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
 split;[apply ArithmeticRawSubstitutionBounds.replacement_envelope;exact HN|].
 split;[apply ArithmeticRawSubstitutionBounds.replacement_envelope;exact HE|].
 split;[apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HT|apply extend_left]|split;[exact HV|exact tt]].
Defined.
Definition scope_head G B O n v (HN:derives G (Le n O))
 (HV:derives G (envelope (exponent O B B) v)) :
 derives G (Le (invoke Scope [n;v]) (limit B O)).
Proof.
 eapply transitive.
 - apply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
   split;[apply ArithmeticRawSubstitutionBounds.replacement_envelope;exact HN|split;[exact HV|exact tt]].
 - apply ArithmeticExponentLaws.monotone;exact (level_increases 2 G (level 3 (exponent O B B))).
Defined.
Definition value_bound G B O v (HV:derives G (envelope (exponent O B B) v)) :
 derives G (Le v (limit B O)).
Proof.
 eapply transitive;[eapply transitive;[apply extend_right|exact HV]|].
 apply ArithmeticExponentLaws.monotone,level_increases.
Defined.
Definition source_cover G B O : derives G (Le B (limit B O)).
Proof. apply value_bound,ArithmeticRawSubstitutionBounds.input_envelope. Defined.
Definition leaf_cover G B O : derives G (Le O (limit B O)).
Proof. apply value_bound,ArithmeticRawSubstitutionBounds.replacement_envelope,reflexive. Defined.
Definition node_envelope:=ArithmeticRawSubstitutionBounds.binary_envelope.

End ArithmeticRawReplacementTotalBounds.
