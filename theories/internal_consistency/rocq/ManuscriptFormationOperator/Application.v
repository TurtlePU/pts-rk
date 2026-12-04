(** The old application is inspected in its own checker. The operator
    formation can come from an independently sized earlier stage. *)
From Stdlib Require Import Lists.List.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFormationGraph Require CutApplication CutCollect RuleGraph MeasuredRow MeasuredGraft CutWalk.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedReplay Require AtOperator Dispatch.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules ArithmeticCheckerRules ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw B R:=(model B R(Succ B)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition code (a:env) p q:=RuleGraph.digit RuleGraph.application a [p;q].
Lemma code_ren a p q f:rn f(code a p q)=code(act f a)(rn f p)(rn f q).
Proof.
 unfold code,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node.
 rewrite !ArithmeticCallSyntax.pair_rename,!ArithmeticTypedSourceApplicationRules.codes_rename.
 unfold RuleGraph.label,RuleGraph.key;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
  ArithmeticCheckerRules.rule_application make ArithmeticHornProofs.head];reflexivity.
Qed.
Theorem with_grade G W0 R0 W1 R1 V1 H1 W R V H Q S b U K a g p q
 (c:=code a p q)(base:=CutApplication.fixed W R V H Q S b c U K)
 (others:Dispatch.remaining)(source:derives G(raw W0 R0))(prior:derives G(raw W1 R1))(height:derives G(Depth.model V1 H1))
 (common:derives G(raw W R))(w0:le G W0 W)(w1:le G W1 W)(v1:le G V1 V)
 (fund:derives G(CutCollect.available base))(fees:derives G(Fees.conditions base))
 (off:derives G(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)))
 (guard:derives G(RuleGraph.guard W0 R0 RuleGraph.application a))
 (formation:derives G(MeasuredRow.pack W1 R1 V1 H1(tj(a 0)(a 1)(binary TPi(a 4)(a 5))(unary TSort g))p))
 (operand:derives G(row W0 R0 Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):
 derives G(CutApplication.result W Q S V H(a 0)(a 1)(a 8)c).
Proof.
 eapply AtOperator.from_digits;[exact others|exact common|exact fund|exact fees|exact off| | |].
 - exact(Carriers.guards _ _ _ _ _ _ _ source common w0 guard).
 - exact(Carriers.pack _ _ _ _ _ _ _ _ _ _ _ prior common height(and_left _ _ _(and_right _ _ _ fund))w1 v1 formation).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ w0 source common operand).
Qed.
Theorem read G F W R V H d D T p Z
 (prior:derives G(CutApplication.result F W R V H d D T p))
 (use:forall J f,mv G J f->forall g,le J g(rn f F)->
 derives J(CutApplication.packed(rn f W)(rn f R)(rn f V)(rn f H)(rn f d)(rn f D)(rn f T)(rn f p)g)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RoundLogic.eliminate _ 1 _ _ _ _ _ prior);intros J f m v fit packet.
 apply(use J f m(v 0)(fit 0 ltac:(auto))).
 unfold RoundLogic.call,CutApplication.pattern,CutApplication.packed,MeasuredRow.pack at 1 in packet;
 rewrite RoundLogic.locals_sub in packet;exact packet.
Qed.
Print Assumptions with_grade.
Print Assumptions read.
