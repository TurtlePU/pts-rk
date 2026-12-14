(** Only existing model conditions and fixed numerical capacity guards. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOffsetSubstitutionSetup ArithmeticOffsetLookupOperations
 ArithmeticOffsetLookupBudget ArithmeticOffsetContextParameters.
Module ArithmeticOffsetContextSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters.
Definition lookup_setup P:=ArithmeticOffsetLookupOperations.ready (substitutions P)
 (src_bound P) (src_original P) (out_bound P) (out_original P).
Definition capacity P:=ArithmeticOffsetLookupBudget.uniform (src_bound P)
 (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))
 (ArithmeticOffsetSubstitutionSetup.offset_bound (substitutions P)) (context_bound P).
Definition conditions P:=And (lookup_setup P)
 (And (Le (amount P) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P)))
 (Le (capacity P) (out_bound P))).
Lemma lookup_setup_rename P f : rename_formula f (lookup_setup P)=lookup_setup (rename_parameters f P).
Proof. unfold lookup_setup;rewrite ArithmeticOffsetLookupOperations.ready_rename;reflexivity. Qed.
Lemma capacity_rename P f : rename_term f (capacity P)=capacity (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite lookup_setup_rename,capacity_rename;reflexivity. Qed.
Definition lookup_ready G P (H:derives G (conditions P)) : derives G (lookup_setup P).
Proof. eapply and_left;exact H. Defined.
Definition amount_bound G P (H:derives G (conditions P)) :
 derives G (Le (amount P) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition head_capacity G P (H:derives G (conditions P)) : derives G (Le (capacity P) (out_bound P)).
Proof. eapply and_right;eapply and_right;exact H. Defined.
End ArithmeticOffsetContextSetup.
