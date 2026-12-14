(** A literal bounded reverse digit history. Digit zero is the normal endpoint, digit l is the current term, and each adjacent pair has an actual normal-step fact. Length and table range remain explicit; no path graph is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalStepProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTableAppend.
Module ArithmeticNormalHistorySyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Definition width M:=Succ M.
Definition limit M l:=Exp (Mul (width M) (Succ l)).
Definition storage M:=limit M M.
Definition append M L l u:=ArithmeticTableAppend.append L (width M) (Succ l) u.
Lemma width_rename M f : rename_term f (width M)=width (rename_term f M).
Proof. reflexivity. Qed.
Lemma width_subst M f : subst_term f (width M)=width (subst_term f M).
Proof. reflexivity. Qed.
Lemma limit_rename M l f : rename_term f (limit M l)=limit (rename_term f M) (rename_term f l).
Proof. reflexivity. Qed.
Lemma limit_subst M l f : subst_term f (limit M l)=limit (subst_term f M) (subst_term f l).
Proof. reflexivity. Qed.
Lemma storage_rename M f : rename_term f (storage M)=storage (rename_term f M).
Proof. reflexivity. Qed.
Lemma storage_subst M f : subst_term f (storage M)=storage (subst_term f M).
Proof. reflexivity. Qed.
Lemma append_rename M L l u f : rename_term f (append M L l u)=append (rename_term f M) (rename_term f L) (rename_term f l) (rename_term f u).
Proof. reflexivity. Qed.
Lemma append_subst M L l u f : subst_term f (append M L l u)=append (subst_term f M) (subst_term f L) (subst_term f l) (subst_term f u).
Proof. reflexivity. Qed.
Definition pair M Q n L k u v:=And (digitF L (width M) (Succ k) u) (And (digitF L (width M) k v) (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v])).
Definition row M Q n L k:=exists_block 2 M (pair (up 2 M) (up 2 Q) (up 2 n) (up 2 L) (up 2 k) (Var 1) (Var 0)).
Definition rows M Q n L l:=before (row (shift_term M) (shift_term Q) (shift_term n) (shift_term L) (Var 0)) l.
Lemma pair_rename M Q n L k u v f : rename_formula f (pair M Q n L k u v)=pair (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f k) (rename_term f u) (rename_term f v).
Proof. unfold pair;cbn [rename_formula];rewrite !bounded_digit_rename,ArithmeticNormalStepProgram.fact_rename;reflexivity. Qed.
Lemma row_rename M Q n L k f : rename_formula f (row M Q n L k)=row (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f k).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.block_rename,pair_rename,!up_rename;reflexivity. Qed.
Lemma rows_rename M Q n L l f : rename_formula f (rows M Q n L l)=rows (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f l).
Proof. unfold rows;rewrite before_rename;rewrite row_rename,!rename_shift;reflexivity. Qed.
Lemma pair_subst M Q n L k u v f : subst_formula f (pair M Q n L k u v)=pair (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f k) (subst_term f u) (subst_term f v).
Proof. unfold pair;cbn [subst_formula];rewrite !bounded_digit_subst,ArithmeticNormalStepProgram.fact_subst;reflexivity. Qed.
Lemma row_subst M Q n L k f : subst_formula f (row M Q n L k)=row (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f k).
Proof. unfold row;rewrite ArithmeticGroundHornSyntax.block_subst,pair_subst,!lifted_up;reflexivity. Qed.
Lemma rows_subst M Q n L l f : subst_formula f (rows M Q n L l)=rows (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f l).
Proof. unfold rows,before,BAll;cbn [subst_formula subst_term];rewrite row_subst,!lift_shift;reflexivity. Qed.
Lemma pair_bounded M Q n L k u v : bounded (pair M Q n L k u v).
Proof. unfold pair;apply bounded_and;[apply digit_bounded|apply bounded_and;[apply digit_bounded|apply ArithmeticNormalStepProgram.fact_bounded]]. Qed.
Lemma row_bounded M Q n L k : bounded (row M Q n L k).
Proof. apply exists_bounded,pair_bounded. Qed.
Lemma rows_bounded M Q n L l : bounded (rows M Q n L l).
Proof. unfold rows,before;apply bounded_all,bounded_imp;[constructor|apply row_bounded]. Qed.
Definition history M Q n u c l L:=And (Le l M) (And (Le (Succ L) (limit M l)) (And (digitF L (width M) Zero c) (And (digitF L (width M) l u) (rows M Q n L l)))).
Definition length_bound G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (Le l M).
Proof. eapply and_left;exact HH. Defined.
Definition table_range G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (Le (Succ L) (limit M l)).
Proof. eapply and_left;eapply and_right;exact HH. Defined.
Definition initial G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (digitF L (width M) Zero c).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HH. Defined.
Definition last G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (digitF L (width M) l u).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HH. Defined.
Definition trace_rows G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (rows M Q n L l).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HH. Defined.
Lemma history_rename M Q n u c l L f : rename_formula f (history M Q n u c l L)=history (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f u) (rename_term f c) (rename_term f l) (rename_term f L).
Proof. unfold history;cbn [rename_formula rename_term];rewrite !bounded_digit_rename,rows_rename;reflexivity. Qed.
Lemma history_subst M Q n u c l L f : subst_formula f (history M Q n u c l L)=history (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f u) (subst_term f c) (subst_term f l) (subst_term f L).
Proof. unfold history;cbn [subst_formula subst_term];rewrite !bounded_digit_subst,rows_subst;reflexivity. Qed.
Lemma history_bounded M Q n u c l L : bounded (history M Q n u c l L).
Proof. unfold history;apply bounded_and;[constructor|];apply bounded_and;[constructor|];apply bounded_and;[apply digit_bounded|];apply bounded_and;[apply digit_bounded|];apply rows_bounded. Qed.
Definition point M Q n u c i l L:=And (Le l i) (history M Q n u c l L).
Definition result M Q n u c i:=exists_block 2 (storage M) (point (up 2 M) (up 2 Q) (up 2 n) (up 2 u) (up 2 c) (up 2 i) (Var 1) (Var 0)).
Lemma point_rename M Q n u c i l L f : rename_formula f (point M Q n u c i l L)=point (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f u) (rename_term f c) (rename_term f i) (rename_term f l) (rename_term f L).
Proof. unfold point;cbn [rename_formula];rewrite history_rename;reflexivity. Qed.
Lemma result_rename M Q n u c i f : rename_formula f (result M Q n u c i)=result (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f u) (rename_term f c) (rename_term f i).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;reflexivity. Qed.
Lemma point_subst M Q n u c i l L f : subst_formula f (point M Q n u c i l L)=point (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f u) (subst_term f c) (subst_term f i) (subst_term f l) (subst_term f L).
Proof. unfold point;cbn [subst_formula];rewrite history_subst;reflexivity. Qed.
Lemma result_subst M Q n u c i f : subst_formula f (result M Q n u c i)=result (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f u) (subst_term f c) (subst_term f i).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;reflexivity. Qed.
Lemma point_bounded M Q n u c i l L : bounded (point M Q n u c i l L).
Proof. apply bounded_and;[constructor|apply history_bounded]. Qed.
Lemma result_bounded M Q n u c i : bounded (result M Q n u c i).
Proof. apply exists_bounded,point_bounded. Qed.

End ArithmeticNormalHistorySyntax.
