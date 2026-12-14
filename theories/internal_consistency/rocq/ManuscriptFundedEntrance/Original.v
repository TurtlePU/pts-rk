(** The original application supplies the operand scope and the raw
    context. Its product formation supplies the family sort and depth. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax ArithmeticNaturalFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row e op xs:=(fact(e 2)(Succ(e 1))op xs).
Definition app (e:env) n f y:env:=fun i=>nth i[e 12;e 13;n;e 15;e 14;e 17;f;e 16;y]Zero.
Definition product (e:env) n i vi g max mx:env:=fun j=>nth j[e 12;e 13;n;e 15;e 14;e 17;i;e 18;vi;g;max;mx]Zero.
Definition data(e:env)n g:=And(row e Natural[e 12;n])(And(row e Context[n;e 13])
 (And(row e Scope[n;e 16])(And(row e Natural[e 15;Succ n])(row e Natural[e 18;g])))).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Local Ltac open_guards h:=unfold RuleGraph.guard in h;
 cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_product make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h;cbn [map subst_term] in h.
Theorem from_guards G e n f y i vi g max mx
 (application:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.application(app e n f y)))
 (formation:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.product(product e n i vi g max mx))):
 derives G(And(data e n g)(row e Substitute[Zero;e 16;e 17;y])).
Proof. open_guards application;open_guards formation;unfold data;repeat first[part application|part formation|apply and_intro]. Qed.
Print Assumptions from_guards.
