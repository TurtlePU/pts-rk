(** The strengthened first slot supplies exactly the product formation used
    in the construction of the two typed application endpoints. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Endpoint.
From ManuscriptMeasuredCongruence Require Input Rows.
From ManuscriptMeasuredRules Require Stronger.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation node:=RuleGraph.application_eq.
Theorem endpoints G W R lo out a p q (raw:derives G(model W R(Succ W)))
 (parent:derives G(fact R(Succ W)Tree[Input.root a p q;RuleGraph.label node a]))
 (guard:derives G(Rows.src W R a))(ticket:derives G(Stronger.ticket W R lo out node a[p;q])):
 derives G(Input.result out a p q).
Proof.
 pose(ordinary:=Stronger.forget G W R lo out node a[p;q]eq_refl parent ticket).
 pose(classifier:=Stronger.classifier G W R lo out node a[p;q]0(a 0)(a 1)(a 6)(a 7)(binary TPi(a 4)(a 5))
  eq_refl ltac:(cbn;lia)eq_refl ticket).
 exact(Endpoint.from_classifier _ _ _ _ _ _ _ _ (Input.Data _ _ _ _ _ _ _ _ raw parent guard ordinary)classifier).
Qed.
Print Assumptions endpoints.
