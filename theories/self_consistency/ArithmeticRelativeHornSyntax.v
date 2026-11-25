(** Positive Horn clauses relative to the ORIGINAL finite syntax model.
    The first recursive_count premises use the new relation; all remaining
    premises are literal guarded facts of the supplied original relation.
    Both kinds retain the ordinary clause's local-variable bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticBoundedClauseSyntax ArithmeticPositiveSyntax ArithmeticPositiveActions
  ArithmeticBoundedHornOperator ArithmeticHornInstanceSyntax ArithmeticFiniteLeastRelation
  ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions.
Module ArithmeticRelativeHornSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Record rule : Type := Rule { body:clause; recursive_count:nat }.
Definition recursive r:=firstn (recursive_count r) (premises (body r)).
Definition external r:=skipn (recursive_count r) (premises (body r)).
Definition rule_operator V R m r := witnesses (local_count (body r)) V
  (Both (Guard (Eq (head (body r)) (Var (local_count (body r)))))
    (Both (Guard (tests (body r)))
      (Both (references (recursive r))
        (Guard (formula_of (references (external r))
          (up (local_count (body r)) R) (up (local_count (body r)) m)))))).
Fixpoint operator P V R m := match P with
| []=>Guard Bot
| r::P=>Either (rule_operator V R m r) (operator P V R m) end.
Lemma recursive_bounds r : Forall (fun t=>term_bound t<=local_count (body r)) (recursive r).
Proof.
  unfold recursive;pose proof (premise_bounds (body r)) as H.
  generalize (recursive_count r);induction H;intros [|k];cbn [firstn];constructor;auto.
Qed.
Lemma external_bounds r : Forall (fun t=>term_bound t<=local_count (body r)) (external r).
Proof.
  unfold external;pose proof (premise_bounds (body r)) as H.
  generalize (recursive_count r);induction H;intros [|k];cbn [skipn];auto;constructor.
Qed.
Lemma rule_bounded V R m r : bounded_expression (rule_operator V R m r).
Proof.
  apply witnesses_bounded,bounded_both;[apply bounded_guard;constructor|].
  apply bounded_both;[apply bounded_guard,tests_bounded|].
  apply bounded_both;[apply references_bounded|apply bounded_guard,formula_bounded,references_bounded].
Qed.
Lemma operator_bounded P V R m : bounded_expression (operator P V R m).
Proof. induction P;cbn [operator];[repeat constructor|constructor;[apply rule_bounded|exact IHP]]. Qed.
Definition finite_model G P V R m n : derives G
  (BEx (capacity n)
    (And (least (ArithmeticPositiveActions.insert (operator P (shift_term V) (shift_term R) (shift_term m))) (Var 0) (shift_term n))
      (closed (ArithmeticPositiveActions.insert (operator P (shift_term V) (shift_term R) (shift_term m))) (Var 0) (shift_term n)))).
Proof. apply ArithmeticFiniteLeastRelation.exists_least_closed,operator_bounded. Defined.
End ArithmeticRelativeHornSyntax.
Print Assumptions ArithmeticRelativeHornSyntax.operator_bounded.
Print Assumptions ArithmeticRelativeHornSyntax.finite_model.
