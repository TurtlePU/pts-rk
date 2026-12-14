(** Consume the certified adjacent row of a reverse history. Digit uniqueness identifies its actual source and destination; no digit selector or semantic interpretation is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalStepProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitUniqueness ArithmeticDigitCertificates.
Module ArithmeticNormalHistoryTraversal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Definition digit_index G T b i j x (HE:derives G (Eq i j)) (HD:derives G (digitF T b i x)) : derives G (digitF T b j x).
Proof. pose proof (eq_subst G i j (digitF (shift_term T) (shift_term b) (Var 0) (shift_term x))) as E;unfold inst in E;rewrite !bounded_digit_subst,!instantiate_shift_term in E;cbn [subst_term replace_zero] in E;exact (E HE HD). Defined.
Definition digit_unique G T b i x y (HX:derives G (digitF T b i x)) (HY:derives G (digitF T b i y)) : derives G (Eq x y).
Proof. apply (ArithmeticDigitUniqueness.unique G T b i x y);apply ArithmeticDigitCertificates.forget_bounds;assumption. Defined.
Definition finish G M L i u c (HE:derives G (Eq i Zero)) (DU:derives G (digitF L (width M) i u)) (DC:derives G (digitF L (width M) Zero c)) : derives G (Eq u c).
Proof. exact (digit_unique G L (width M) Zero u c (digit_index G L (width M) i Zero u HE DU) DC). Defined.
Definition next M Q n L a u v:=And (digitF L (width M) a v) (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v]).
Lemma next_rename M Q n L a u v f : rename_formula f (next M Q n L a u v)=next (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f a) (rename_term f u) (rename_term f v).
Proof. unfold next;cbn [rename_formula];rewrite bounded_digit_rename,width_rename,ArithmeticNormalStepProgram.fact_rename;reflexivity. Qed.
Lemma next_subst M Q n L a u v f : subst_formula f (next M Q n L a u v)=next (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f a) (subst_term f u) (subst_term f v).
Proof. unfold next;cbn [subst_formula];rewrite bounded_digit_subst,width_subst,ArithmeticNormalStepProgram.fact_subst;reflexivity. Qed.
Definition result M Q n L a u:=BEx M (next (shift_term M) (shift_term Q) (shift_term n) (shift_term L) (shift_term a) (shift_term u) (Var 0)).
Lemma result_rename M Q n L a u f : rename_formula f (result M Q n L a u)=result (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f a) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite next_rename,!rename_shift;reflexivity. Qed.
Lemma result_subst M Q n L a u f : subst_formula f (result M Q n L a u)=result (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f a) (subst_term f u).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite next_subst,!lift_shift;reflexivity. Qed.
Definition introduce G M Q n L a u v (HN:derives G (next M Q n L a u v)) : derives G (result M Q n L a u).
Proof. apply (ex_intro _ _ v);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite next_subst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;[apply reflects;exact (field_bound G Q (Succ M) Context [n;u;v] 2 (and_right _ _ _ HN))|exact HN]. Defined.
Definition pair_next G M Q n L i a u x v (HE:derives G (Eq i (Succ a))) (DU:derives G (digitF L (width M) i u)) (HP:derives G (pair M Q n L a x v)) : derives G (result M Q n L a u).
Proof.
 pose proof (digit_unique G L (width M) (Succ a) x u (and_left _ _ _ HP) (digit_index G L (width M) i (Succ a) u HE DU)) as EU.
 apply (introduce G M Q n L a u v);apply and_intro;[eapply and_left;eapply and_right;exact HP|].
 eapply (ArithmeticFactTransport.transport G Q (Succ M) Context [n;x;v] [n;u;v]);[exact (eq_reflexivity G n,(EU,(eq_reflexivity G v,tt)))|eapply and_right;eapply and_right;exact HP].
Defined.
Definition from_row G M Q n L i a u (HE:derives G (Eq i (Succ a))) (DU:derives G (digitF L (width M) i u)) (HR:derives G (row M Q n L a)) : derives G (result M Q n L a u).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HE) as PE;unfold raise in PE;cbn [rename_formula rename_term] in PE.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ DU) as PD;unfold raise in PD;rewrite bounded_digit_rename,width_rename in PD.
 unfold row in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR];unfold raise;rewrite result_rename.
 eapply (pair_next _ (up 2 M) (up 2 Q) (up 2 n) (up 2 L) (up 2 i) (up 2 a) (up 2 u) (Var 1) (Var 0));[apply under;exact PE|apply under;exact PD|apply here].
Defined.
Definition previous G M Q n L i a u (HE:derives G (Eq i (Succ a))) (DU:derives G (digitF L (width M) i u)) (HR:derives G (rows M Q n L i)) : derives G (result M Q n L a u).
Proof. eapply from_row;[exact HE|exact DU|eapply ArithmeticNormalHistoryRows.use_rows;[exact HR|eapply right_equality;[apply symmetry;exact HE|apply reflexive]]]. Defined.
Definition shorten G M Q n L i a (HA:derives G (Le a i)) (HR:derives G (rows M Q n L i)) : derives G (rows M Q n L a).
Proof.
 pose proof (renaming _ _ Datatypes.S HA) as PA;cbn [rename_formula rename_term] in PA.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite rows_rename in PR.
 unfold rows,before;apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?C _=>change (derives C (row (shift_term M) (shift_term Q) (shift_term n) (shift_term L) (Var 0))) end.
 eapply ArithmeticNormalHistoryRows.use_rows;[do 2 apply under;exact PR|eapply transitive;[apply here|do 2 apply under;exact PA]].
Defined.
Definition split_all : derives [] (All (Or (Eq (Var 0) Zero) (BEx (Var 0) (Eq (Var 1) (Succ (Var 0)))))).
Proof.
 apply induct;[repeat constructor| |].
 - cbn [inst subst_formula subst_term replace_zero];apply or_left,eq_reflexivity.
 - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst lift_subst];apply or_right,(ex_intro _ _ (Var 0));cbn [inst subst_formula subst_term replace_zero];apply and_intro;[apply successor_right,reflexive|apply eq_reflexivity].
Defined.
Definition split G i : derives G (Or (Eq i Zero) (BEx i (Eq (shift_term i) (Succ (Var 0))))).
Proof. pose proof (all_elim G _ i (closed G _ split_all)) as D;cbn [inst subst_formula subst_term replace_zero lift_subst] in D;exact D. Defined.

End ArithmeticNormalHistoryTraversal.
