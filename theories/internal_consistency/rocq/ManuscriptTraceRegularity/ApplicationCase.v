(** The original rule-6 child list supplies both the measured operator and
    the operand. The only inductive hypothesis is inside the literal ticket. *)
From Stdlib Require Import List.
From ManuscriptTraceRegularity Require Trace Children.
From ManuscriptTaggedApplication Require Occurrence.
From ManuscriptFormationOperator Require Reserve Application.
From ManuscriptFormationGraph Require RuleGraph.
From SourceInduction Require Assembler.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticEquality ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticTreeCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation key:=ManuscriptFormationOperator.Application.code.

Lemma retarget G z c d D T d' D' T' (ed:derives G(Eq d d'))(ec:derives G(Eq D D'))(et:derives G(Eq T T'))
 (src:derives G(Reserve.typed z d D T c)):derives G(Reserve.typed z d' D' T' c).
Proof.
 pose(a:=eq_subst G d d'(Reserve.typed(sh z)(Var 0)(sh D)(sh T)(sh c))ed).
 pose(b:=eq_subst G D D'(Reserve.typed(sh z)(sh d')(Var 0)(sh T)(sh c))ec).
 pose(t:=eq_subst G T T'(Reserve.typed(sh z)(sh d')(sh D')(Var 0)(sh c))et).
 unfold inst in a,b,t;rewrite !Reserve.applied,!instantiate_shift_term in a,b,t;exact(t(b(a src))).
Qed.
Lemma typing G z c d D s T (selected:derives G(Reserve.typed z d D T c)):derives G(Trace.property z c(tj d D s T)).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?F::?C) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G z F);
 pose(physical:=here C F)end.
 unfold up in physical;rewrite ArithmeticTypedSourceTreeViews.tj_rename in physical.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ physical)as [num [ctx [sub typ]]].
 pose proof(m _ selected)as old;rewrite Reserve.moved in old.
 exact(retarget _ _ _ _ _ _ _ _ _ num ctx typ old).
Qed.
Theorem run G extra W R lo hi a p q cs
 (src:derives G(model W R(Succ W)))
 (node:derives G(fact R(Succ W)Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (order:derives G(Eq cs(codes[p;q])))
 (fund:derives G(Assembler.ticket 2 2442 (Trace.template extra) W R hi cs (RuleGraph.kids RuleGraph.application a)lo)):
 derives G(Trace.property hi(key a p q)(RuleGraph.label RuleGraph.application a)).
Proof.
 pose(fn:=tj(a 0)(a 1)(a 6)(binary TPi(a 4)(a 5))).
 pose(arg:=tj(a 0)(a 1)(a 7)(a 4)).
 pose(first:=Children.next G 1 (Trace.template extra) W R lo p (codes[q]) fn [arg] cs order
    (and_right _ _ _(and_right _ _ _ fund))).
 pose(second:=Children.next G 0 (Trace.template extra) W R lo q (codes[]) arg [] (codes[q])
    (eq_reflexivity _ _)(and_right _ _ _(and_right _ _ _ first))).
 pose(grow:=and_left _ _ _ fund).
 pose(operator:=Trace.specialize G extra lo p (a 0)(a 1)(a 6)(binary TPi(a 4)(a 5))W R grow
   (and_left _ _ _ first)(and_left _ _ _(and_right _ _ _ first))).
 apply typing. exact(Occurrence.build G W R lo hi a p q src grow(and_left _ _ _(and_right _ _ _ fund))node guard operator(and_left _ _ _ second)).
Qed.
Print Assumptions run.
