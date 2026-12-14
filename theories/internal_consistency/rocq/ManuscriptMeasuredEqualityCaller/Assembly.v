(** Combine the completed physical cases. On application equality the
    remaining output is regularity of the substituted classifier itself. *)
From Stdlib Require Import List.
From ManuscriptMeasuredRules Require Generic Classifier Stronger Propagation.
From ManuscriptMeasuredBeta Require Classified.
From ManuscriptMeasuredEqConversion Require Endpoint.
From ManuscriptEqualityFamily Require Ticket.
From ManuscriptMeasuredCongruence Require Input Rows.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Reserve.
From SourceInduction Require Assembler PacketSchedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rich:=ManuscriptMeasuredRules.Classifier.joint.
Local Abbreviation app:=RuleGraph.application_eq.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Definition application_classifier:=forall G W R lo out (a:env) p q,
 derives G(raw W R) -> derives G(tree W R(Input.root a p q)(RuleGraph.label app a)) ->
 derives G(Rows.src W R a) -> derives G(Stronger.ticket W R lo out app a[p;q]) ->
 derives G(Reserve.typed out(a 0)(a 1)(a 10)(Input.root a p q)).

Theorem application (formation:application_classifier):Generic.at_rule rich app.
Proof.
 intros G W R lo out a ps size model node guard bill.
 destruct ps as [|p [|q [|s tail]]];try discriminate.
 apply(ManuscriptMeasuredRules.Classifier.put _ _ _ _ _ _ _ _
   (ManuscriptEqualityFamily.Ticket.endpoints G W R lo out a p q model node guard bill)).
 exact(formation _ _ _ _ _ _ _ _ model node guard bill).
Qed.
Record remaining:Type:=Remaining {
 sort_case:Generic.at_rule rich RuleGraph.sort;
 variable_case:Generic.at_rule rich RuleGraph.variable;
 product_case:Generic.at_rule rich RuleGraph.product;
 lambda_case:Generic.at_rule rich RuleGraph.abstraction;
 product_equality:Generic.at_rule rich RuleGraph.product_eq;
 lambda_equality:Generic.at_rule rich RuleGraph.lambda_eq;
 applied_family:application_classifier
}.
Definition rule (rest:remaining)(k:RuleGraph.instruction):Generic.at_rule rich k:=
 match k return Generic.at_rule rich k with
 |RuleGraph.empty=>Propagation.empty
 |RuleGraph.extend=>Propagation.extend
 |RuleGraph.sort=>sort_case rest
 |RuleGraph.variable=>variable_case rest
 |RuleGraph.product=>product_case rest
 |RuleGraph.abstraction=>lambda_case rest
 |RuleGraph.application=>Propagation.application
 |RuleGraph.conversion=>Propagation.conversion
 |RuleGraph.reflexivity_rule=>Stronger.reflexivity_rule
 |RuleGraph.symmetry=>Propagation.symmetry_rule
 |RuleGraph.transitivity_rule=>Propagation.transitivity_rule
 |RuleGraph.beta=>ManuscriptMeasuredBeta.Classified.at_rule
 |RuleGraph.product_eq=>product_equality rest
 |RuleGraph.lambda_eq=>lambda_equality rest
 |RuleGraph.application_eq=>application(applied_family rest)
 |RuleGraph.conversion_eq=>ManuscriptMeasuredEqConversion.Endpoint.classified
 end.
Theorem builders (rest:remaining):Assembler.original_builders 2442 rich.
Proof.
 pose(build:=fun k=>Generic.builder rich k(rule rest k)).
 split;[exact(build RuleGraph.empty)|].
 split;[exact(build RuleGraph.extend)|].
 split;[exact(build RuleGraph.sort)|].
 split;[exact(build RuleGraph.variable)|].
 split;[exact(build RuleGraph.product)|].
 split;[exact(build RuleGraph.abstraction)|].
 split;[exact(build RuleGraph.application)|].
 split;[exact(build RuleGraph.conversion)|].
 split;[exact(build RuleGraph.reflexivity_rule)|].
 split;[exact(build RuleGraph.symmetry)|].
 split;[exact(build RuleGraph.transitivity_rule)|].
 split;[exact(build RuleGraph.beta)|].
 split;[exact(build RuleGraph.product_eq)|].
 split;[exact(build RuleGraph.lambda_eq)|].
 split;[exact(build RuleGraph.application_eq)|].
 split;[exact(build RuleGraph.conversion_eq)|].
 exact tt.
Qed.
Print Assumptions application.
Print Assumptions builders.
