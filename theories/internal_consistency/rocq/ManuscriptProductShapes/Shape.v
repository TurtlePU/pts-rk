(** Source-only product decomposition needed by the signed consumer. *)
From Stdlib Require Import List.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation t:=Query.trace.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation occ G e d D s x:=(Agreement.occurrence G(t e)(e 2)d D s x).
Record parts G(e a:env)X Y:Type:=Parts{
 dl:term;dr:term;bl:term;br:term;
 left_domain:occ G e(a 0)(a 1)(a 4)dl;right_domain:occ G e(a 0)(a 1)(a 5)dr;
 left_family:occ G e(a 3)(ext(a 1)(a 4))(a 6)bl;right_family:occ G e(a 3)(ext(a 1)(a 5))(a 7)br;
 left_wire:derives G(Eq(TypingProgram.prod(a 8)(a 9)dl bl)X);
 right_wire:derives G(Eq(TypingProgram.prod(a 8)(a 9)dr br)Y)
}.
Definition use G e a X Y Z:=forall J f,mv G J f->
 parts J(act f e)(act f a)(rename_term f X)(rename_term f Y)->derives J(rename_formula f Z).
Definition producer:=forall G(e a:env)p q lo X Y Z,
 Fold.world G e->derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.product_eq a)->
 derives G(Le(RuleGraph.digit RuleGraph.product_eq a[p;q])(t e 8))->
 derives G(Le(e 0)lo)->derives G(Le(ArithmeticTermTowerBounds.iterate 8140 lo)(t e 0))->
 Intake.physical G(e 0)(e 1)lo true(Fields.regs true a(a 13)(a 12))p q Zero->
 occ G e(a 0)(a 1)(binary TPi(a 4)(a 6))X->
 occ G e(a 0)(a 1)(binary TPi(a 5)(a 7))Y->use G e a X Y Z->derives G Z.
