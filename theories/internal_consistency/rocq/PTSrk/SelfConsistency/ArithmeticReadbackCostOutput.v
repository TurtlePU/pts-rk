(** Bounded actual expansion-count witnesses and a polynomial call carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticReadbackCostProgram.
Module ArithmeticReadbackCostOutput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticReadbackCostProgram.ArithmeticReadbackCostProgram.
Definition limit V:=Add (query true V V) (query false V V).
Lemma limit_rename V f : rename_term f (limit V)=limit (rename_term f V).
Proof. unfold limit,query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma limit_subst V f : subst_term f (limit V)=limit (subst_term f V).
Proof. unfold limit,query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition head_bound G normal V W d j (HC:derives G (Le (limit V) W))
 (HD:derives G (Le d V)) (HJ:derives G (Le j d)) : derives G (Le (query normal d j) W).
Proof.
 eapply transitive;[|exact HC].
 eapply transitive with (t:=query normal V V).
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HD|apply pair_monotone;[eapply transitive;[exact HJ|exact HD]|apply reflexive]]].
 - destruct normal;[apply extend_right|apply extend_left].
Defined.
Definition sum_pair G a b : derives G (Le (Add a b) (ArithmeticTreeCodes.ArithmeticTreeCodes.pair_term a b)).
Proof. eapply transitive;[apply square_lower|]. eapply transitive;[apply extend_left|apply extend_right]. Defined.
Definition measured W H normal d:=BEx d (fact (shift_term W) (shift_term H) normal (shift_term d) (Var 0)).
Lemma measured_bounded W H normal d : bounded (measured W H normal d).
Proof. apply bounded_ex,fact_bounded. Qed.
Lemma measured_rename W H normal d f : rename_formula f (measured W H normal d)=
 measured (rename_term f W) (rename_term f H) normal (rename_term f d).
Proof. unfold measured,BEx;cbn [rename_formula rename_term];rewrite fact_rename;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma measured_subst W H normal d f : subst_formula f (measured W H normal d)=
 measured (subst_term f W) (subst_term f H) normal (subst_term f d).
Proof. unfold measured,BEx;cbn [subst_formula subst_term];rewrite fact_subst;
 cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G W H normal d j (HB:derives G (Le j d))
 (HF:derives G (fact W H normal d j)) : derives G (measured W H normal d).
Proof.
 apply (ex_intro _ _ j);cbn [inst subst_formula subst_term replace_zero];rewrite fact_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition code_equal G W H normal d e (HE:derives G (Eq d e))
 (HF:derives G (measured W H normal d)) : derives G (measured W H normal e).
Proof.
 pose proof (eq_subst G d e (measured (shift_term W) (shift_term H) normal (Var 0))) as D.
 unfold inst in D;rewrite !measured_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 exact (D HE HF).
Defined.
End ArithmeticReadbackCostOutput.
Print Assumptions ArithmeticReadbackCostOutput.head_bound.
Print Assumptions ArithmeticReadbackCostOutput.introduce.
Print Assumptions ArithmeticReadbackCostOutput.code_equal.
