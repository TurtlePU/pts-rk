(** Context size follows the original source code. The accepted offset is
    identified with its constructed, bounded output; no target-table growth
    is fed back into the next binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftTotality ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetScopedFunctionality ArithmeticContextViews ArithmeticContextInsertionBounds ArithmeticOffsetLookupOperations ArithmeticOffsetContextParameters ArithmeticOffsetContextData ArithmeticOffsetContextSetup.
Module ArithmeticOffsetContextBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticContextViews.ArithmeticContextViews ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters ArithmeticOffsetContextData.ArithmeticOffsetContextData ArithmeticOffsetContextSetup.ArithmeticOffsetContextSetup.
Definition substitutions_ready G P (HC:derives G (conditions P)) :
 derives G (ArithmeticOffsetSubstitutionSetup.conditions (substitutions P)).
Proof. eapply ArithmeticOffsetLookupOperations.setup;exact (lookup_ready G P HC). Defined.
Definition source_ready G P (HC:derives G (conditions P)) :
 derives G (model (src_bound P) (src_original P) (Succ (src_bound P))).
Proof. eapply ArithmeticOffsetLookupOperations.source_model;exact (lookup_ready G P HC). Defined.
Definition offset_envelope G P n k t u (HC:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (fact (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
  (Succ (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))) Scope [n;t]))
 (HO:derives G (offset P k t u)) :
 derives G (envelope (ArithmeticOffsetShiftEnvelopes.exponent (amount P) n t) u).
Proof.
 pose proof (substitutions_ready G P HC) as MS.
 pose proof (amount_bound G P HC) as HD.
 pose proof (ArithmeticOffsetSubstitutionSetup.coherence_conditions G (substitutions P) MS) as MC.
 pose proof (renaming _ _ S MS) as PM;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in PM.
 pose proof (renaming _ _ S HD) as PD.
 pose proof (renaming _ _ S HK) as PK.
 pose proof (renaming _ _ S HS) as PS;rewrite fact_rename in PS;cbn [map] in PS.
 pose proof (renaming _ _ S HO) as PO;rewrite offset_rename in PO.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G
  (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))
  (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
  (ArithmeticOffsetSubstitutionSetup.offset_bound (substitutions P))
  (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P))
  (ArithmeticOffsetSubstitutionSetup.offset_table (substitutions P)) (amount P) n k t
  (ArithmeticOffsetSubstitutionSetup.source_model G (substitutions P) MS)
  (ArithmeticOffsetShiftCoherenceSetup.original_model G _ MC)
  (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ MC)
  (ArithmeticOffsetSubstitutionSetup.offset_capacity G (substitutions P) MS) HD HK HS)|].
 unfold shift_formula;rewrite envelope_rename,ArithmeticOffsetShiftEnvelopes.exponent_rename.
 eapply left_equality;[apply addition_left;eapply (ArithmeticOffsetScopedFunctionality.unique _
  (ArithmeticOffsetSubstitutionSetup.rename_parameters S (substitutions P)) (shift_term n));
  [relax PM|relax PD|relax PK|relax PS|eapply and_right;eapply and_right;apply here|relax PO]|].
 eapply and_left;eapply and_right;apply here.
Defined.
Definition declaration G P n D A (HC:derives G (conditions P))
 (HS:derives G (scoped P (Succ n) (binary GExtend D A))) :
 derives G (fact (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
 (Succ (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))) Scope [n;A]).
Proof.
 eapply ArithmeticOffsetLookupOperations.source_fact;[exact (lookup_ready G P HC)|].
 eapply ex_elim;[exact (context_children G (src_bound P) (src_original P) (Succ n) D A (source_ready G P HC) HS)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply two_equal;[|apply eq_reflexivity|eapply and_right;eapply and_right;eapply and_right;apply here].
 apply symmetry;eapply imp_elim;[apply arithmetic,successor_injective|eapply and_left;eapply and_right;apply here].
Defined.
Definition lifted G P n D k E A B (HC:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (scoped P (Succ n) (binary GExtend D A)))
 (HO:derives G (offset P k A B)) (HE:derives G (enclosed P D E)) :
 derives G (enclosed P (binary GExtend D A) (binary GExtend E B)).
Proof.
 eapply (ArithmeticContextInsertionBounds.lifted G (seed P) (Add n (amount P)) D A E B);
 [|exact HE|exact (offset_envelope G P n k A B HC HK (declaration G P n D A HC HS) HO)].
 apply ArithmeticAdditionOrder.monotone;[|exact (amount_bound G P HC)].
 apply forget_successor,reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 0 HS).
Defined.
End ArithmeticOffsetContextBounds.
Print Assumptions ArithmeticOffsetContextBounds.offset_envelope.
Print Assumptions ArithmeticOffsetContextBounds.lifted.
