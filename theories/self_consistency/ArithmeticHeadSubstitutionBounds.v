(** One fixed query carrier bounds all substituted head-path clauses, including unchanged counts, weak descriptors and constructed intermediate terms. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionOperations ArithmeticHeadSubstitutionSyntax ArithmeticHeadPathProgram ArithmeticStandardBounds ArithmeticNormalizedProgram.
Module ArithmeticHeadSubstitutionBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHeadSubstitutionSetup.ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionOperations.ArithmeticHeadSubstitutionOperations ArithmeticHeadSubstitutionSyntax.ArithmeticHeadSubstitutionSyntax.
Definition fields P V:=Succ (Add V (sub_bound P)).
Definition limit P V:=ArithmeticStandardBounds.limit (fields P V).
Lemma fields_rename P V f : rename_term f (fields P V)=fields (rename_parameters f P) (rename_term f V).
Proof. reflexivity. Qed.
Lemma fields_subst P V f : subst_term f (fields P V)=fields (subst_parameters f P) (subst_term f V).
Proof. reflexivity. Qed.
Lemma limit_rename P V f : rename_term f (limit P V)=limit (rename_parameters f P) (rename_term f V).
Proof. unfold limit;rewrite ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Lemma limit_subst P V f : subst_term f (limit P V)=limit (subst_parameters f P) (subst_term f V).
Proof. unfold limit;rewrite ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Definition source_cover G P V t (H:derives G (Le t V)) : derives G (Le t (fields P V)).
Proof. apply successor_right;eapply transitive;[exact H|apply extend_right]. Defined.
Definition sub_cover G P V t (H:derives G (Le t (sub_bound P))) : derives G (Le t (fields P V)).
Proof. apply successor_right;eapply transitive;[exact H|apply extend_left]. Defined.
Definition carrier_cover G P V W (HC:derives G (Le (limit P V) W)) : derives G (Le (fields P V) W).
Proof. apply ArithmeticStandardBounds.source_cover;exact HC. Defined.
Definition root_bound G P V H W n k v t j u a b (HC:derives G (Le (limit P V) W))
 (HP:derives G (ArithmeticHeadPathProgram.fact V H (Succ n) t j u))
 (HI:derives G (substituted P k v t a)) (HO:derives G (substituted P k v u b)) : derives G (Le (ArithmeticHeadPathProgram.query n a j b) W).
Proof.
 eapply ArithmeticStandardBounds.head_bound;[exact HC| | | |].
 - apply source_cover,forget_successor;exact (source_field G V H (Succ n) t j u 0 HP).
 - apply sub_cover;exact (sub_field G P k v t a 3 HI).
 - apply source_cover;exact (source_field G V H (Succ n) t j u 2 HP).
 - apply sub_cover;exact (sub_field G P k v u b 3 HO). Defined.
Definition weak_cover G P V W n t d u (HM:derives G (conditions P)) (HC:derives G (Le (limit P V) W))
 (HF:derives G (weak_source P n t d u)) : derives G (Le d W).
Proof.
 eapply transitive;[apply sub_cover|exact (carrier_cover G P V W HC)].
 eapply transitive;[apply reflects;exact (field_bound G (source_aux P) (Succ (source_bound P)) (slot WeakTarget) [Succ n;t;d;u] 2 HF)|exact (source_to_sub G P HM)]. Defined.
Definition intermediate_cover G P V W k v t a (HC:derives G (Le (limit P V) W)) (HF:derives G (substituted P k v t a)) : derives G (Le a W).
Proof. eapply transitive;[apply sub_cover;exact (sub_field G P k v t a 3 HF)|exact (carrier_cover G P V W HC)]. Defined.

End ArithmeticHeadSubstitutionBounds.
