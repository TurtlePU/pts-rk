(** Rewrite the actual local fields of an observer or original substitution clause. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticFactTransport.
From ObserverSubstitution Require Import ShiftResources.
From ObserverSubstitution Require Import CutInduction.
From ObserverContraction Require Import Join.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sh:=shift_term.
Ltac substitute_field eqn body substlaw arg :=
 lazymatch type of eqn with derives ?G (Eq ?x ?y)=>
 let h:=fresh in pose proof (eq_subst G x y body) as h;unfold inst in h;rewrite !substlaw,!map_sh,!instantiate_shift_term in h;exact (h eqn arg) end.
Lemma aligned_k G P k a E F u z (H:derives G (Eq k z)) (V:derives G (aligned P k a E F u)):derives G (aligned P z a E F u).
Proof. substitute_field H (aligned (map_terms sh P) (Var 0) (sh a) (sh E) (sh F) (sh u)) aligned_sub V. Qed.
Lemma aligned_u G P k a E F u z (H:derives G (Eq u z)) (V:derives G (aligned P k a E F u)):derives G (aligned P k a E F z).
Proof. substitute_field H (aligned (map_terms sh P) (sh k) (sh a) (sh E) (sh F) (Var 0)) aligned_sub V. Qed.
Lemma rebuilt_b G P tag a F b q d z (H:derives G (Eq b z)) (V:derives G (rebuilt P tag a F b q d)):derives G (rebuilt P tag a F z q d).
Proof. substitute_field H (rebuilt (map_terms sh P) tag (sh a) (sh F) (Var 0) (sh q) (sh d)) rebuilt_sub V. Qed.
Lemma rebuilt_q G P tag a F b q d z (H:derives G (Eq q z)) (V:derives G (rebuilt P tag a F b q d)):derives G (rebuilt P tag a F b z d).
Proof. substitute_field H (rebuilt (map_terms sh P) tag (sh a) (sh F) (sh b) (Var 0) (sh d)) rebuilt_sub V. Qed.
Lemma rebuilt_d G P tag a F b q d z (H:derives G (Eq d z)) (V:derives G (rebuilt P tag a F b q d)):derives G (rebuilt P tag a F b q z).
Proof. substitute_field H (rebuilt (map_terms sh P) tag (sh a) (sh F) (sh b) (sh q) (Var 0)) rebuilt_sub V. Qed.
Lemma price_for_q G P tag a F b q d z (H:derives G (Eq q z)) (V:derives G (price_for P tag a F b q d)):derives G (price_for P tag a F b z d).
Proof. substitute_field H (price_for (map_terms sh P) tag (sh a) (sh F) (sh b) (Var 0) (sh d)) price_sub V. Qed.
Lemma price_for_d G P tag a F b q d z (H:derives G (Eq d z)) (V:derives G (price_for P tag a F b q d)):derives G (price_for P tag a F b q z).
Proof. substitute_field H (price_for (map_terms sh P) tag (sh a) (sh F) (sh b) (sh q) (Var 0)) price_sub V. Qed.
