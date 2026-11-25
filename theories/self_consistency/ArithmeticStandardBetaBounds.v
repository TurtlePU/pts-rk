(** Derive the literal beta weak/head query bounds and exact charge capacity inside EA. Loose field maxima are used only for storage; the reduction bound retains the actual structural count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardExtensionBounds ArithmeticCountedModelBounds ArithmeticBetaPrefix ArithmeticStandardExtensionBudget ArithmeticStandardSubstitutionBudget ArithmeticStructuralCallBounds ArithmeticNormalizedProgram ArithmeticHeadPathProgram ArithmeticStandardBounds.
Module ArithmeticStandardBetaBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds.

Definition binary_monotone G tag a b x y (HA:derives G (Le a x)) (HB:derives G (Le b y)) : derives G (Le (binary tag a b) (binary tag x y)).
Proof. unfold binary,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;assumption]. Defined.
Definition redex_bound G B ann body arg
 (HA:derives G (Le ann B)) (HB:derives G (Le body B)) (HU:derives G (Le arg B)) :
 derives G (Le (ArithmeticBetaPrefix.redex ann body arg) (fields B)).
Proof. eapply transitive;[|apply field_redex].
 unfold ArithmeticBetaPrefix.redex;apply binary_monotone;[apply binary_monotone|]. all: eapply transitive;[eassumption|apply extend_right]. Defined.
Definition charge_maximum G B h hf i l z
 (HH:derives G (Le h B)) (HF:derives G (Le hf B)) (HI:derives G (Le i B))
 (HL:derives G (Le l B)) (HZ:derives G (Le z (ArithmeticCountedModelBounds.nodes B))) :
 derives G (Le (ArithmeticStandardExtensionBudget.beta_charge h hf i l z) (maximum_charge B)).
Proof. unfold maximum_charge,ArithmeticStandardExtensionBudget.beta_charge.
 apply ArithmeticAdditionOrder.monotone;[exact HH|apply ArithmeticAdditionOrder.monotone;[exact HF|apply successor_monotone;exact (ArithmeticStandardSubstitutionBudget.monotone G i z l B (ArithmeticCountedModelBounds.nodes B) B HI HZ HL)]]. Defined.
Definition charge_bound G B h hf i l z
 (HH:derives G (Le h B)) (HF:derives G (Le hf B)) (HI:derives G (Le i B))
 (HL:derives G (Le l B)) (HZ:derives G (Le z (ArithmeticCountedModelBounds.nodes B))) :
 derives G (Le (ArithmeticStandardExtensionBudget.beta_charge h hf i l z) (final_normal B)).
Proof. eapply transitive;[exact (charge_maximum G B h hf i l z HH HF HI HL HZ)|eapply transitive;[apply field_charge|apply normal_fields]]. Defined.
Definition one_field G B : derives G (Le (Succ Zero) (fields B)).
Proof. eapply transitive;[|apply field_charge].
 unfold maximum_charge,ArithmeticStandardExtensionBudget.beta_charge.
 do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply successor_monotone,ArithmeticOrderDeductions.zero.
Defined.
Definition source_field G B n (HN:derives G (Le n B)) : derives G (Le n (fields B)).
Proof. eapply transitive;[exact HN|apply field_source]. Defined.
Definition substitution_field G B a (HA:derives G (Le a (ArithmeticCountedModelBounds.sub B))) : derives G (Le a (fields B)).
Proof. eapply transitive;[exact HA|apply field_substitution]. Defined.
Definition weak_bound G B n ann body arg a
 (HN:derives G (Le n B)) (HA:derives G (Le ann B)) (HB:derives G (Le body B)) (HU:derives G (Le arg B))
 (HO:derives G (Le a (ArithmeticCountedModelBounds.sub B))) :
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;ArithmeticBetaPrefix.redex ann body arg;ArithmeticBetaPrefix.marker;a]) (final_normal B)).
Proof. exact (ArithmeticStandardBounds.head_bound G (fields B) (final_normal B) n (ArithmeticBetaPrefix.redex ann body arg) ArithmeticBetaPrefix.marker a (normal_queries G B) (source_field G B n HN) (redex_bound G B ann body arg HA HB HU) (field_marker G B) (substitution_field G B a HO)). Defined.
Definition zero_head_bound G B n a
 (HN:derives G (Le n B)) (HO:derives G (Le a (ArithmeticCountedModelBounds.sub B))) :
 derives G (Le (ArithmeticHeadPathProgram.query n a Zero a) (final_path B)).
Proof. apply (ArithmeticStandardBounds.head_bound G (final_normal B));[apply path_limit|eapply transitive;[exact HN|apply source_normal]| |apply ArithmeticOrderDeductions.zero|]. all: eapply transitive;[exact (substitution_field G B a HO)|apply normal_fields]. Defined.
Definition beta_head_bound G B n ann body arg a
 (HN:derives G (Le n B)) (HA:derives G (Le ann B)) (HB:derives G (Le body B)) (HU:derives G (Le arg B))
 (HO:derives G (Le a (ArithmeticCountedModelBounds.sub B))) :
 derives G (Le (ArithmeticHeadPathProgram.query n (ArithmeticBetaPrefix.redex ann body arg) (Succ Zero) a) (final_path B)).
Proof. apply (ArithmeticStandardBounds.head_bound G (final_normal B));[apply path_limit|eapply transitive;[exact HN|apply source_normal]|eapply transitive;[exact (redex_bound G B ann body arg HA HB HU)|apply normal_fields]|eapply transitive;[apply one_field|apply normal_fields]|eapply transitive;[exact (substitution_field G B a HO)|apply normal_fields]]. Defined.

End ArithmeticStandardBetaBounds.
