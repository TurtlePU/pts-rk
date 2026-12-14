(** All quantified fields are bounded by the actual source/lifted scope certificates. No new field-bound or semantic premise is required to instantiate the totality invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram.
Module ArithmeticRawReplacementTotalUse.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax.
Definition source_field G P n t i (H:derives G (source P n t)) :
 derives G (Le (nth i [n;t] Zero) (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Scope [n;t] i H). Defined.
Definition base_field G P n k E i (H:derives G (base_scoped P n k E)) :
 derives G (Le (nth i [n;k;E] Zero) (ArithmeticIteratedEnvironmentSetup.source_bound (environments P))).
Proof. apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] i H). Defined.
Definition lifted_field G P n k L i (H:derives G (lifted_scoped P n k L)) :
 derives G (Le (nth i [n;k;L] Zero) (environment_bound P)).
Proof. apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;L] i H). Defined.
Definition quantifier_base G P : derives G (Le (ArithmeticIteratedEnvironmentSetup.source_bound (environments P)) (quantifier_bound P)).
Proof. apply extend_right. Defined.
Definition quantifier_source G P : derives G (Le (source_bound P) (quantifier_bound P)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition quantifier_environment G P : derives G (Le (environment_bound P) (quantifier_bound P)).
Proof. eapply transitive;apply extend_left. Defined.
Definition use_at G P t n k E d L (HP:derives G (at_code P t))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P (Add k d) t))
 (HR:derives G (represented P d E L)) (HL:derives G (lifted_scoped P (Add n d) (Add k d) L)) :
 derives G (certificate P (Add k d) (Add n d) L t).
Proof.
 pose (a:=fun z=>match z with 0=>L|1=>d|2=>E|3=>k|_=>n end).
 assert (BA:forall z,z<5->derives G (Le (a z) (quantifier_bound P))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold a.
 - eapply transitive;[exact (lifted_field G P (Add n d) (Add k d) L 2 HL)|apply quantifier_environment].
 - eapply transitive;[eapply transitive;[apply extend_left|exact (source_field G P (Add k d) t 0 HT)]|apply quantifier_source].
 - eapply transitive;[exact (base_field G P n k E 2 HE)|apply quantifier_base].
 - eapply transitive;[exact (base_field G P n k E 1 HE)|apply quantifier_base].
 - eapply transitive;[exact (base_field G P n k E 0 HE)|apply quantifier_base]. }
 pose proof (assigned 5 G (quantifier_bound P) _ a BA HP) as D.
 rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HE) HT) HR) HL).
Defined.

End ArithmeticRawReplacementTotalUse.
