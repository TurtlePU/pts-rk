(** A polynomial destination bound and an actual bounded Shift/Scope result.
    No exponentiation or source-model bound enters the destination capacity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticDigitBounds ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairSquaring ArithmeticScopePolynomialRecovery.
Module ArithmeticPolynomialShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition query n t:=Add (invoke Shift [n;t;ArithmeticPairSquaring.square t])
 (invoke Scope [Succ n;ArithmeticPairSquaring.square t]).
Definition capacity n t:=ArithmeticScopePolynomialRecovery.capacity (query n t).
Definition result W T n k t:=BEx (ArithmeticPairSquaring.square t)
 (And (fact (shift_term T) (Succ (shift_term W)) Shift [shift_term k;shift_term t;Var 0])
 (fact (shift_term T) (Succ (shift_term W)) Scope [Succ (shift_term n);Var 0])).
Lemma query_rename n t f : rename_term f (query n t)=query (rename_term f n) (rename_term f t).
Proof. unfold query,ArithmeticPairSquaring.square;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma query_subst n t f : subst_term f (query n t)=query (subst_term f n) (subst_term f t).
Proof. unfold query,ArithmeticPairSquaring.square;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Lemma capacity_rename n t f : rename_term f (capacity n t)=capacity (rename_term f n) (rename_term f t).
Proof. unfold capacity;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,query_rename;reflexivity. Qed.
Lemma capacity_subst n t f : subst_term f (capacity n t)=capacity (subst_term f n) (subst_term f t).
Proof. unfold capacity;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,query_subst;reflexivity. Qed.
Lemma result_bounded W T n k t : bounded (result W T n k t).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma result_rename W T n k t f : rename_formula f (result W T n k t)=
 result (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f t).
Proof. unfold result,BEx,ArithmeticPairSquaring.square;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma result_subst W T n k t f : subst_formula f (result W T n k t)=
 result (subst_term f W) (subst_term f T) (subst_term f n) (subst_term f k) (subst_term f t).
Proof. unfold result,BEx,ArithmeticPairSquaring.square;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G W T n k t u (HU:derives G (Le u (ArithmeticPairSquaring.square t)))
 (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HS:derives G (fact T (Succ W) Scope [Succ n;u])) : derives G (result W T n k t).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero];rewrite !fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HU|apply and_intro;assumption].
Defined.
Definition shift_head G n k t u (HK:derives G (Le k n))
 (HU:derives G (Le u (ArithmeticPairSquaring.square t))) : derives G (Le (invoke Shift [k;t;u]) (query n t)).
Proof.
 eapply transitive;[|apply extend_right].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HK|]].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HU|apply reflexive]].
Defined.
Definition output_head G n t u (HU:derives G (Le u (ArithmeticPairSquaring.square t))) :
 derives G (Le (invoke Scope [Succ n;u]) (query n t)).
Proof.
 eapply transitive;[|apply extend_left].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|]].
 apply pair_monotone;[exact HU|apply reflexive].
Defined.
Definition input_head G n t : derives G (Le (invoke Scope [n;t]) (query n t)).
Proof.
 eapply transitive;[|exact (output_head G n t t (ArithmeticPairSquaring.lower G t))].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_right,reflexive|apply reflexive]].
Defined.
End ArithmeticPolynomialShiftSyntax.
Print Assumptions ArithmeticPolynomialShiftSyntax.introduce.
