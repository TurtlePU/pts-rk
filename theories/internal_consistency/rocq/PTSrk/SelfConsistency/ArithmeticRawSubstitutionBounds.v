(** Fixed elementary raw-substitution envelope. The offset carrier is fixed; source-code gaps pay for binder depth and both annotated children. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.
Module ArithmeticRawSubstitutionBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition exponent O n t:=ArithmeticShiftEnvelopes.exponent (Add O n) t.
Definition limit B O:=Exp (level 5 (exponent O B B)).
Lemma exponent_rename O n t f : rename_term f (exponent O n t)=exponent (rename_term f O) (rename_term f n) (rename_term f t).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma exponent_subst O n t f : subst_term f (exponent O n t)=exponent (subst_term f O) (subst_term f n) (subst_term f t).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma limit_rename B O f : rename_term f (limit B O)=limit (rename_term f B) (rename_term f O).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst B O f : subst_term f (limit B O)=limit (subst_term f B) (subst_term f O).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition monotone G O n t m s (HN:derives G (Le n m)) (HT:derives G (Le t s)) : derives G (Le (exponent O n t) (exponent O m s)).
Proof. apply ArithmeticShiftEnvelopes.monotone;[apply ArithmeticAdditionOrder.right_monotone;exact HN|exact HT]. Defined.
Definition input_envelope G O n t : derives G (envelope (exponent O n t) t).
Proof. apply ArithmeticShiftEnvelopes.input_envelope,extend_left. Defined.
Definition replacement_envelope G O n t v (HV:derives G (Le v O)) : derives G (envelope (exponent O n t) v).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HV|].
 eapply transitive;apply extend_right. Defined.
Definition call_bound G B O k v t u (HK:derives G (Le k B)) (HV:derives G (Le v O)) (HT:derives G (Le t B))
 (HU:derives G (envelope (exponent O B B) u)) : derives G (Le (invoke Substitute [k;v;t;u]) (limit B O)).
Proof. apply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
 split;[apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HK|apply extend_left]|].
 split;[apply replacement_envelope;exact HV|].
 split;[apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HT|apply extend_left]|split;[exact HU|exact tt]]. Defined.
Definition binary_envelope G O q n a b x y
 (HA:derives G (envelope (exponent O n a) x)) (HB:derives G (envelope (exponent O (next q n) b) y)) :
 derives G (envelope (exponent O n (binary (tag q) a b)) (binary (tag q) x y)).
Proof. apply ArithmeticShiftNodeEnvelopes.binary_envelope;[exact HA|].
 eapply enlarge;[|exact HB].
 apply ArithmeticShiftEnvelopes.monotone;[|apply reflexive].
 destruct q;cbn [next];try apply reflexive.
 all: eapply left_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive]. Defined.

End ArithmeticRawSubstitutionBounds.
