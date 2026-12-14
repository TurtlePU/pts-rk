(** The original finite arithmetic Horn program as a positive bounded operator.
    Heads, premises and arithmetic guards are retained literally. Only local
    witnesses and referenced labels receive explicit finite bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticTraceSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation
  ArithmeticFiniteSetActions ArithmeticCheckerRules.
Module ArithmeticBoundedHornOperator.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveActions.ArithmeticPositiveActions ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Fixpoint references ts := match ts with
| []=>Guard (Eq Zero Zero)
| t::ts=>Both (Reference t) (references ts) end.
Fixpoint witnesses k V e := match k with
| 0=>e
| S k=>SomeValue V (witnesses k (shift_term V) e) end.
Definition clause_operator V c := witnesses (local_count c) V
  (Both (Guard (Eq (head c) (Var (local_count c))))
    (Both (Guard (tests c)) (references (premises c)))).
Fixpoint operator P V := match P with
| []=>Guard Bot
| c::P=>Either (clause_operator V c) (operator P V) end.
Lemma references_bounded ts : bounded_expression (references ts).
Proof. induction ts;cbn [references];repeat constructor;assumption. Qed.
Lemma witnesses_bounded k : forall V e,bounded_expression e->bounded_expression (witnesses k V e).
Proof. induction k;intros;cbn [witnesses];[assumption|constructor;apply IHk;assumption]. Qed.
Lemma tests_bounded gs : bounded (functional (conjunction (map constraint_formula gs))).
Proof.
  induction gs as [|g gs IH];cbn [conjunction map functional];[constructor|].
  apply bounded_and;[destruct g;constructor|exact IH].
Qed.
Lemma clause_bounded V c : bounded_expression (clause_operator V c).
Proof.
  apply witnesses_bounded,bounded_both;[apply bounded_guard;constructor|].
  apply bounded_both;[apply bounded_guard,tests_bounded|apply references_bounded].
Qed.
Lemma operator_bounded P V : bounded_expression (operator P V).
Proof. induction P;cbn [operator];[repeat constructor|constructor;[apply clause_bounded|exact IHP]]. Qed.
Definition finite_model G P V n : derives G
  (BEx (capacity n)
    (And (least (insert (operator P (shift_term V))) (Var 0) (shift_term n))
      (closed (insert (operator P (shift_term V))) (Var 0) (shift_term n)))).
Proof. apply ArithmeticFiniteLeastRelation.exists_least_closed,operator_bounded. Defined.
Definition checker_finite_model G V n := finite_model G ArithmeticCheckerRules.program V n.
End ArithmeticBoundedHornOperator.
Print Assumptions ArithmeticBoundedHornOperator.operator_bounded.
Print Assumptions ArithmeticBoundedHornOperator.finite_model.
Print Assumptions ArithmeticBoundedHornOperator.checker_finite_model.
