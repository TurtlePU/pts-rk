(** Construct and recover genuine mixed-cutoff offsets by scoped totality and inclusion of gaps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses
 ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftExtension ArithmeticOffsetScopedFunctionality ArithmeticFusedFutureMixedSyntax ArithmeticFusedFutureMixedOffsets ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticModelCarrier.
Module ArithmeticFusedFutureMixedComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.

Local Abbreviation off:=ArithmeticOffsetSubstitutionSyntax.offset.
Local Abbreviation scope P n t:=(ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;t]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition data P n i k d e t u:=And (conditions P) (And (scope P n t) (And (Le i n) (And (Le i k)
 (And (Le k (Add i d)) (And (Le (Add d e) (source_bound P)) (off P i d t u)))))).
Lemma data_ren P n i k d e t u f:rename_formula f (data P n i k d e t u)=data (rename_parameters f P) (rename_term f n) (rename_term f i) (rename_term f k) (rename_term f d) (rename_term f e) (rename_term f t) (rename_term f u).
Proof. unfold data;cbn [rename_formula];rewrite conditions_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticOffsetSubstitutionSyntax.offset_rename;reflexivity. Qed.
Definition agree G P n i k d e t u v z (a:derives G (data P n i k d e t u)) (b:derives G (off P k e u v)) (c:derives G (off P i (Add d e) t z)):derives G (Eq v z).
Proof. pose proof (and_left _ _ _ a) as hp.
 eapply (ArithmeticFusedFutureMixedOffsets.compare G (coherence P) t n i k d e u v z);[exact (coherence_conditions _ _ hp)| |unfold ArithmeticFusedFutureMixedSyntax.edges;repeat first [field a|exact b|exact c|apply and_intro]].
 eapply (ArithmeticModelCarrier.original_fact _ (source_bound P) (offset_bound P) (source_table P));[exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ hp)|exact (source_model _ _ hp)|exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (coherence_conditions _ _ hp))|field a].
Defined.
Definition image G P k d t x y (eq:derives G (Eq x y)) (sh:derives G (off P k d t x)):derives G (off P k d t y).
Proof. eapply ArithmeticFactTransport.transport;[|exact sh];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eq|exact tt]]]]. Defined.
Definition compose G P n i k d e t u v (a:derives G (data P n i k d e t u)) (tail:derives G (off P k e u v)):derives G (off P i (Add d e) t v).
Proof. pose proof (renaming _ _ Datatypes.S a) as aa;rewrite data_ren in aa.
 pose proof (renaming _ _ Datatypes.S tail) as tt;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in tt.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G P n i (Add d e) t ltac:(field a) ltac:(field a) ltac:(field a) ltac:(field a))|].
 unfold shift_formula;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename;eapply image;[apply symmetry;eapply (agree _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term i) (shift_term k) (shift_term d) (shift_term e) (shift_term t) (shift_term u));[apply under;exact aa|apply under;exact tt|eapply and_right;apply here]|eapply and_right;apply here].
Defined.
Definition recover G P n i k d e t u v (a:derives G (data P n i k d e t u)) (middle:derives G (scope P (Add n d) u)) (whole:derives G (off P i (Add d e) t v)):derives G (off P k e u v).
Proof. pose proof (renaming _ _ Datatypes.S a) as aa;rewrite data_ren in aa.
 pose proof (renaming _ _ Datatypes.S whole) as yy;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in yy.
 assert (ke:derives G (Le k (Add n d))) by (eapply transitive;[field a|apply ArithmeticAdditionOrder.monotone;[field a|apply reflexive]]).
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G P (Add n d) k e u ltac:(field a) (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G d e) ltac:(field a)) ke middle)|].
 unfold shift_formula;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename;eapply image;[eapply (agree _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term i) (shift_term k) (shift_term d) (shift_term e) (shift_term t) (shift_term u));[apply under;exact aa|eapply and_right;apply here|apply under;exact yy]|eapply and_right;apply here].
Defined.
End ArithmeticFusedFutureMixedComposition.
Print Assumptions ArithmeticFusedFutureMixedComposition.compose.
Print Assumptions ArithmeticFusedFutureMixedComposition.recover.
