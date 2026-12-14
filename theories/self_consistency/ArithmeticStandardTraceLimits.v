(** Explicit bounds for constructing standard readback models. The seed is
    quadratic in the original carriers; no output or normalization bound is
    assumed. This is an elementary local bound, not a supplied-tower theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSuccessorDeductions ArithmeticProductComparison ArithmeticPairDeductions ArithmeticExponentLaws ArithmeticMultiplicationOrder ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFiniteSetActions ArithmeticReadbackScopeBounds
 ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget ArithmeticReadbackTraceErasureBounds
 ArithmeticStandardTraceParameters ArithmeticStandardTraceBudget ArithmeticStandardTraceSyntax.
Module ArithmeticStandardTraceLimits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters
 ArithmeticStandardTraceBudget.ArithmeticStandardTraceBudget ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition base P:=Add (syntax_bound P) (Add (source_normal_bound P) (Add (path_bound P) (standard_bound P))).
Lemma base_rename P f : rename_term f (base P)=base (rename_parameters f P).
Proof. unfold base;cbn [rename_term];reflexivity. Qed.
Lemma base_subst P f : subst_term f (base P)=base (subst_parameters f P).
Proof. unfold base;cbn [subst_term];reflexivity. Qed.
Definition bound P:=Mul (Succ (base P)) (Succ (base P)).
Lemma bound_rename P f : rename_term f (bound P)=bound (rename_parameters f P).
Proof. unfold bound;cbn [rename_term];rewrite ?base_rename;reflexivity. Qed.
Lemma bound_subst P f : subst_term f (bound P)=bound (subst_parameters f P).
Proof. unfold bound;cbn [subst_term];rewrite ?base_subst;reflexivity. Qed.
Definition syntax_limit P:=Add (ArithmeticReadbackScopeBounds.limit (syntax_bound P) (source_normal_bound P)) (ArithmeticReadbackScopeBounds.limit Zero (path_bound P)).
Lemma syntax_limit_rename P f : rename_term f (syntax_limit P)=syntax_limit (rename_parameters f P).
Proof. unfold syntax_limit;cbn [rename_term];rewrite ?ArithmeticReadbackScopeBounds.limit_rename;reflexivity. Qed.
Lemma syntax_limit_subst P f : subst_term f (syntax_limit P)=syntax_limit (subst_parameters f P).
Proof. unfold syntax_limit;cbn [subst_term];rewrite ?ArithmeticReadbackScopeBounds.limit_subst;reflexivity. Qed.
Definition normal_limit P:=ArithmeticHeadReadbackEnvelope.limit (bound P).
Lemma normal_limit_rename P f : rename_term f (normal_limit P)=normal_limit (rename_parameters f P).
Proof. unfold normal_limit;cbn [rename_term];rewrite ?ArithmeticHeadReadbackEnvelope.limit_rename,?bound_rename;reflexivity. Qed.
Lemma normal_limit_subst P f : subst_term f (normal_limit P)=normal_limit (subst_parameters f P).
Proof. unfold normal_limit;cbn [subst_term];rewrite ?ArithmeticHeadReadbackEnvelope.limit_subst,?bound_subst;reflexivity. Qed.
Definition trace_limit P:=ArithmeticReadbackTraceBudget.trace_limit (bound P).
Lemma trace_limit_rename P f : rename_term f (trace_limit P)=trace_limit (rename_parameters f P).
Proof. unfold trace_limit;cbn [rename_term];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_rename,?bound_rename;reflexivity. Qed.
Lemma trace_limit_subst P f : subst_term f (trace_limit P)=trace_limit (subst_parameters f P).
Proof. unfold trace_limit;cbn [subst_term];rewrite ?ArithmeticReadbackTraceBudget.trace_limit_subst,?bound_subst;reflexivity. Qed.
Definition cost_limit P:=ArithmeticReadbackTraceBudget.cost_limit (bound P).
Lemma cost_limit_rename P f : rename_term f (cost_limit P)=cost_limit (rename_parameters f P).
Proof. unfold cost_limit;cbn [rename_term];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_rename,?bound_rename;reflexivity. Qed.
Lemma cost_limit_subst P f : subst_term f (cost_limit P)=cost_limit (subst_parameters f P).
Proof. unfold cost_limit;cbn [subst_term];rewrite ?ArithmeticReadbackTraceBudget.cost_limit_subst,?bound_subst;reflexivity. Qed.
Definition erasure_limit P:=Add (normal_limit P) (ArithmeticReadbackTraceErasureBounds.limit (trace_limit P)).
Lemma erasure_limit_rename P f : rename_term f (erasure_limit P)=erasure_limit (rename_parameters f P).
Proof. unfold erasure_limit;cbn [rename_term];rewrite ?normal_limit_rename,?ArithmeticReadbackTraceErasureBounds.limit_rename,?trace_limit_rename;reflexivity. Qed.
Lemma erasure_limit_subst P f : subst_term f (erasure_limit P)=erasure_limit (subst_parameters f P).
Proof. unfold erasure_limit;cbn [subst_term];rewrite ?normal_limit_subst,?ArithmeticReadbackTraceErasureBounds.limit_subst,?trace_limit_subst;reflexivity. Qed.
Definition model_limit P:=Add (syntax_limit P) (Add (normal_limit P) (Add (path_bound P) (Add (trace_limit P) (Add (cost_limit P) (erasure_limit P))))).
Lemma model_limit_rename P f : rename_term f (model_limit P)=model_limit (rename_parameters f P).
Proof. unfold model_limit;cbn [rename_term];rewrite ?syntax_limit_rename,?normal_limit_rename,?trace_limit_rename,?cost_limit_rename,?erasure_limit_rename;reflexivity. Qed.
Lemma model_limit_subst P f : subst_term f (model_limit P)=model_limit (subst_parameters f P).
Proof. unfold model_limit;cbn [subst_term];rewrite ?syntax_limit_subst,?normal_limit_subst,?trace_limit_subst,?cost_limit_subst,?erasure_limit_subst;reflexivity. Qed.
Definition storage P:=capacity (Succ (model_limit P)).
Lemma storage_rename P f : rename_term f (storage P)=storage (rename_parameters f P).
Proof. unfold storage,capacity;cbn [rename_term];rewrite ?model_limit_rename;reflexivity. Qed.
Lemma storage_subst P f : subst_term f (storage P)=storage (subst_parameters f P).
Proof. unfold storage,capacity;cbn [subst_term];rewrite ?model_limit_subst;reflexivity. Qed.
Ltac sum_cover := first [apply reflexive|apply extend_right|apply ArithmeticDigitBounds.extend_left|
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left];sum_cover].
Definition base_cover G P : derives G (Le (base P) (bound P)).
Proof. unfold bound;eapply transitive;[apply successor_right,reflexive|apply ArithmeticPairDeductions.square_lower]. Defined.
Definition syntax_cover G P : derives G (Le (syntax_bound P) (bound P)).
Proof. eapply transitive with (t:=base P);[unfold base;sum_cover|apply base_cover]. Defined.
Definition normal_cover G P : derives G (Le (source_normal_bound P) (bound P)).
Proof. eapply transitive with (t:=base P);[unfold base;sum_cover|apply base_cover]. Defined.
Definition path_cover G P : derives G (Le (path_bound P) (bound P)).
Proof. eapply transitive with (t:=base P);[unfold base;sum_cover|apply base_cover]. Defined.
Definition standard_cover G P : derives G (Le (standard_bound P) (bound P)).
Proof. eapply transitive with (t:=base P);[unfold base;sum_cover|apply base_cover]. Defined.
Definition accepted_budget G P n t j u (HF:derives G (source P n t j u)) :
 derives G (Le (budget j u) (bound P)).
Proof.
 assert (BJ:derives G (Le j (base P))).
 { eapply transitive;[apply reflects;exact (field_bound G (standard_table P) (Succ (standard_bound P)) Context [n;t;j;u] 2 HF)|unfold base;sum_cover]. }
 assert (BU:derives G (Le u (base P))).
 { eapply transitive;[apply reflects;exact (field_bound G (standard_table P) (Succ (standard_bound P)) Context [n;t;j;u] 3 HF)|unfold base;sum_cover]. }
 unfold budget,bound;apply ArithmeticProductComparison.monotone;[apply successor_monotone;exact BJ|apply successor_right;exact BU].
Defined.
Definition capacity_monotone G V Z (H:derives G (Le V Z)) : derives G (Le (capacity (Succ V)) (capacity (Succ Z))).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;exact H. Defined.
End ArithmeticStandardTraceLimits.
Print Assumptions ArithmeticStandardTraceLimits.accepted_budget.
Print Assumptions ArithmeticStandardTraceLimits.capacity_monotone.
