(** A genuine simultaneous raw replacement funds all its sweeps from the same visible input row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticWorkerBodyParallelInputs ArithmeticRawReplacementProgram ArithmeticBoundedRawTransfer ArithmeticUniformRawReplacement ArithmeticTowerRowSyntax ArithmeticTermTowerBounds
 ArithmeticTowerFixedIteration ArithmeticTowerSyntax ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep
 ArithmeticParallelRoundResources ArithmeticParallelRounds ArithmeticParallelRoundsCertificate ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation.
Module ArithmeticParallelReplacementTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassBounds.ArithmeticParallelPassBounds
 ArithmeticParallelRoundSyntax.ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep.ArithmeticParallelRoundStep ArithmeticParallelRoundResources.ArithmeticParallelRoundResources.
Local Abbreviation size:=ArithmeticUniformRawReplacement.size.
Definition row P j w r:=And (Le (last (ArithmeticTowerFixedIteration.advance 306 j) r) (height P))
 (ArithmeticBoundedDigits.digitF (tower P) (base P) j w).
Lemma row_rename P j w r f:rename_formula f (row P j w r)=row (map_fields (rename_term f) P) (rename_term f j) (rename_term f w) (rename_term f r).
Proof. unfold row,last;cbn [rename_formula rename_term];rewrite ArithmeticTowerFixedIteration.advance_rename,ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Definition source_price G n w u (N:derives G (Le n w)) (U:derives G (Le u (size w))):derives G (Le (Add n u) (ArithmeticTermTowerBounds.iterate 306 w)).
Proof. change (derives G (Le (Add n u) (ArithmeticTermTowerBounds.iterate 2 (ArithmeticTermTowerBounds.iterate 304 w)))).
 apply ArithmeticTermTowerBounds.sum_bound;[eapply transitive;[exact N|apply ArithmeticTermTowerBounds.increasing]|eapply transitive;[exact U|apply ArithmeticWorkerBodyParallelInputs.size_bound]]. Defined.
Definition replacement w R n E t u:=ArithmeticRawReplacementProgram.fact R (Succ (size w)) ArithmeticRawReplacementProgram.Replace [n;E;t;u].
Definition result P w R E t r:=BEx (size w) (And (replacement (shift_term w) (shift_term R) (shift_term (depth P)) (shift_term E) (shift_term t) (Var 0))
 (trace (map_fields shift_term P) (Var 0) (shift_term r))).
Lemma replacement_rename w R n E t u f:rename_formula f (replacement w R n E t u)=replacement (rename_term f w) (rename_term f R) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f u).
Proof. unfold replacement;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [rename_term map];rewrite ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Lemma replacement_subst w R n E t u f:subst_formula f (replacement w R n E t u)=replacement (subst_term f w) (subst_term f R) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f u).
Proof. unfold replacement;rewrite ArithmeticRawReplacementProgram.fact_subst;cbn [subst_term map];rewrite ArithmeticUniformRawReplacement.size_subst;reflexivity. Qed.
Lemma result_rename P w R E t r f:rename_formula f (result P w R E t r)=result (map_fields (rename_term f) P) (rename_term f w) (rename_term f R) (rename_term f E) (rename_term f t) (rename_term f r).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite replacement_rename,trace_rename,one_ren,!rename_shift,ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Lemma result_subst P w R E t r f:subst_formula f (result P w R E t r)=result (map_fields (subst_term f) P) (subst_term f w) (subst_term f R) (subst_term f E) (subst_term f t) (subst_term f r).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite replacement_subst,trace_subst,!ArithmeticDigitSubstitution.lift_shift,ArithmeticUniformRawReplacement.size_subst.
 assert (K:map_fields (subst_term (lift_subst f)) (map_fields shift_term P)=map_fields shift_term (map_fields (subst_term f) P))
 by (destruct P;unfold map_fields;cbn;f_equal;apply ArithmeticDigitSubstitution.lift_shift).
 rewrite K;reflexivity. Qed.
Definition pack G P w R E t r u (U:derives G (Le u (size w))) (C:derives G (replacement w R (depth P) E t u)) (H:derives G (trace P u r)):derives G (result P w R E t r).
Proof. unfold result,BEx;eapply ex_intro with (t:=u);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite replacement_subst,trace_subst,one_inst,!instantiate_shift_term.
 apply and_intro;[exact U|apply and_intro;assumption]. Defined.
Definition one G h M b T n p w S R j E t r (P:derives G (ready M p))
 (F:derives G (ArithmeticTowerSyntax.segment h M b T)) (J:derives G (row (setup h M b T n p) j w r)) (N:derives G (Le n w))
 (MS:derives G (model (size w) S (Succ (size w)))) (H:derives G (ArithmeticWorkerBodyParallelInputs.item w S R n E t)):
 derives G (result (setup h M b T n p) w R E t r).
Proof.
 pose proof (renaming _ _ Datatypes.S P) as P1;rewrite ready_rename in P1.
 pose proof (renaming _ _ Datatypes.S F) as F1;rewrite ArithmeticTowerRowSyntax.segment_rename in F1.
 pose proof (renaming _ _ Datatypes.S J) as J1;rewrite row_rename in J1.
 pose proof (renaming _ _ Datatypes.S N) as N1;cbn [rename_formula] in N1.
 pose proof (renaming _ _ Datatypes.S MS) as M1;rewrite model_rename in M1;cbn [rename_term] in M1;rewrite !ArithmeticUniformRawReplacement.size_rename in M1.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite result_rename.
 match goal with |-derives ?K _=>
 assert (U:derives K (Le (Var 0) (size (shift_term w)))) by
 (unfold shift_term;rewrite <-ArithmeticUniformRawReplacement.size_rename;eapply and_left;apply here);
 assert (R1:derives K (replacement (shift_term w) (shift_term R) (shift_term n) (shift_term E) (shift_term t) (Var 0))) by
 (unfold replacement,shift_term;rewrite <-ArithmeticUniformRawReplacement.size_rename;eapply and_left;eapply and_right;apply here);
 assert (S1:derives K (fact (shift_term S) (Succ (size (shift_term w))) Scope [shift_term n;Var 0])) by
 (unfold shift_term;rewrite <-ArithmeticUniformRawReplacement.size_rename;do 2 eapply and_right;apply here);
 pose (Q:=setup (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (acted Datatypes.S p));
 assert (L:derives K (Le (last (ArithmeticTowerFixedIteration.advance 306 (shift_term j)) (shift_term r)) (shift_term h))) by (eapply and_left;apply under;exact J1);
 eapply pack;[exact U|exact R1|];
 eapply (ArithmeticParallelRounds.run K (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (acted Datatypes.S p) (shift_term r) (ArithmeticTowerFixedIteration.advance 306 (shift_term j)) (ArithmeticTermTowerBounds.iterate 306 (shift_term w)) (Var 0));[apply under;exact P1|apply under;exact F1|];
 eapply ArithmeticParallelRoundsCertificate.scoped_input;[apply under;exact P1|apply under;exact M1|apply under;exact F1|exact L|
 eapply jump;[apply under;exact F1|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]|eapply and_right;apply under;exact J1]|
 eapply source_price;[apply under;exact N1|exact U]|exact S1]
 end.
Defined.
End ArithmeticParallelReplacementTrace.
Print Assumptions ArithmeticParallelReplacementTrace.one.
