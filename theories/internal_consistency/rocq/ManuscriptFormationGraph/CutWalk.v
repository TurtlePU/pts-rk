(** Bounded mutual replay of single cut and weakening. Primitive adapters see
    one inspected original clause, its guards and physical children. They can
    select a CutPlan action under bounded witnesses. No induction hypothesis
    or requested result certificate is passed to the adapters. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredGraft CutState CutCollect CutBranches CutPlan CutClause CutRequests RuleGraph Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticFiniteSetActions
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticDomainSyntax ArithmeticDigitSubstitution ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma values_ren xs W R a f:
 rename_formula f(ArithmeticClauseInvariant.values(ArithmeticHornInstanceSyntax.predicate R(Succ W))(map(subst_term a)xs))=
 ArithmeticClauseInvariant.values(ArithmeticHornInstanceSyntax.predicate(rn f R)(Succ(rn f W)))(map(subst_term(act f a))xs).
Proof. induction xs as [|x xs ih];[reflexivity|].
 cbn[map ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas];cbn[rename_formula];f_equal;[|exact ih].
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst;cbn[rename_formula];rewrite ArithmeticFiniteSetActions.member_rename,
  ArithmeticDigitSubstitution.rename_subst_term;cbn[rename_term];rewrite ArithmeticDigitSubstitution.rename_subst_term;reflexivity. Qed.
Definition adapters req X:=forall G mode e v s k a ps Z,
 derives G(subst_formula e X)->derives G(CutBranches.setup e)->derives G(CutState.ready req mode e v s)->
 derives G(Eq(RuleGraph.label k a)(v 1))->
 derives G(Eq(MeasuredGraft.digit(RuleGraph.label k a)(RuleGraph.key k a)ps)(v 0))->
 derives G(RuleGraph.guard(e 1)(e 2)k a)->derives G(RuleGraph.tests k a)->
 length ps=length(RuleGraph.kids k a)->CutPlan.source_children G e v ps(RuleGraph.kids k a)->
 (forall J f,mv G J f->CutPlan.plan J req mode(act f e)(act f v)(rn f s) k(act f a)(map(rn f)ps)->
 derives J(rename_formula f Z))->derives G Z.
Theorem clause G req X mode e v s k a cs (A:adapters req X)(extra:derives G(subst_formula e X))(F:derives G(CutBranches.setup e))
 (D:derives G(CutState.ready req mode e v s))(P:derives G(CutRequests.history req e s))
 (label:derives G(Eq(RuleGraph.label k a)(v 1)))
 (root:derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)cs))(v 0)))
 (children:derives G(fact(e 2)(Succ(e 1))Children[cs;codes(RuleGraph.kids k a)]))
 (guards:derives G(RuleGraph.guard(e 1)(e 2)k a))(tests:derives G(RuleGraph.tests k a)):
 derives G(CutState.answer e(v 3)s).
Proof.
 pose(fee:=and_left _ _ _ F);pose(dim:=and_left _ _ _(and_right _ _ _ fee)).
 pose(raw:=and_left _ _ _(and_right _ _ _ F)).
 pose(dep:=and_left _ _ _(and_right _ _ _(and_right _ _ _ D))).
 eapply(Children.open_list _ _ _ _ _ _ _ _ _ _ _ _ raw dim root children dep).
 intros J f ps m size physical rows;rewrite CutState.answer_ren.
 pose proof(m _ F)as M;rewrite CutBranches.setup_ren in M;pose(d:=CutBranches.moved _ _ _ _ _ _ _ _ m D).
 pose proof(m _ label)as L;cbn[rename_formula]in L;rewrite CutClause.label_ren in L.
 pose proof(m _ root)as R;cbn[rename_formula]in R;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in R.
 assert(shape:derives J(Eq(MeasuredGraft.digit(RuleGraph.label k(act f a))(RuleGraph.key k(act f a))ps)(rn f(v 0)))).
 { eapply ArithmeticEquality.transitivity;[|exact R];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact physical]]. }
 pose proof(m _ guards)as guards0;unfold RuleGraph.guard in guards0;rewrite values_ren in guards0.
 pose proof(m _ tests)as tests0;unfold RuleGraph.tests in tests0;rewrite ArithmeticFormulaActions.rename_subst_formula in tests0.
 assert(positions:CutPlan.source_children J(act f e)(act f v)ps(RuleGraph.kids k(act f a))).
 { intros i idx;rewrite <-CutClause.kids_ren,length_map in idx;destruct(rows i idx)as [r [_ h]].
   rewrite <-CutClause.kids_ren,<-CutPlan.slot_ren;exact(r,h). }
 pose proof(m _ extra)as ext;rewrite ArithmeticFormulaActions.rename_subst_formula in ext.
 eapply(A J mode(act f e)(act f v)(rn f s)k(act f a)ps _ ext M d L shape guards0 tests0);[rewrite <-CutClause.kids_ren,length_map;exact size|exact positions|].
 intros K g move plan;rewrite CutState.answer_ren.
 pose proof(move _ M)as N;rewrite CutBranches.setup_ren in N.
 refine(CutPlan.execute _ _ _ _ _ _ _ _ _ N (CutBranches.moved _ _ _ _ _ _ _ _ move d)
  (CutBranches.past_move _ _ _ _ _ _ move(CutBranches.past_move _ _ _ _ _ _ m P)) _ plan).
 rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ move positions).
Qed.
Theorem advance req X (A:adapters req X) G e s mode
 (F0:derives G(subst_formula e(And X(CutBranches.setup Var))))(P:derives G(CutRequests.history req e s)):
 derives G(instance 8(CutState.body req)mode e s Var).
Proof.
 pose proof(and_right G(subst_formula e X)(subst_formula e(CutBranches.setup Var))F0)as F;
 pose proof(and_left G(subst_formula e X)(subst_formula e(CutBranches.setup Var))F0)as extra;rewrite CutBranches.setup_sub in F;rewrite CutState.instantiate;apply imp_intro.
 pose(d:=here G(CutState.ready req mode e Var s)).
 pose(raw:=and_left _ _ _(and_right _ _ _ F));pose(tree:=and_left _ _ _(and_right _ _ _ d)).
 eapply(CutClause.tree _ _ _ _ _ _ (under _ _ _ raw)tree);intros k J f a cs m label root ls guards tests;rewrite CutState.answer_ren.
 pose proof(m _ (under _ _ _ F))as fee;rewrite CutBranches.setup_ren in fee.
 pose proof(m _ (under _ _ _ extra))as ext;rewrite ArithmeticFormulaActions.rename_subst_formula in ext.
 exact(clause _ _ _ _ _ _ _ _ _ _ A ext fee(CutBranches.moved _ _ _ _ _ _ _ _ m d)
 (CutBranches.past_move _ _ _ _ _ _ m(under _ _ _ P))label root ls guards tests).
Qed.
Theorem run G req X mode e v s (bounded_req:forall b,bounded(req b))(A:adapters req X)(extra:derives G(subst_formula e X))
 (F:derives G(CutBranches.setup e))(fit:CutRequests.fit G e v)(D:derives G(CutState.ready req mode e v s)):
 derives G(CutState.answer e(v 3)s).
Proof.
 assert(fee:derives G(subst_formula e(And X(CutBranches.setup Var))))by(change(derives G(And(subst_formula e X)(subst_formula e(CutBranches.setup Var))));rewrite CutBranches.setup_sub;exact(and_intro _ _ _ extra F)).
 pose(all:=BoundedWalk.all 8(CutState.body req)(And X(CutBranches.setup Var))(CutState.bounded_body _ bounded_req)(advance req X A) G e fee).
 pose proof(all_elim _ _ s all)as out;rewrite prop_inst in out.
 pose proof(read G 8(CutState.body req)mode e s v out fit)as worker;rewrite CutState.instantiate in worker.
 exact(imp_elim _ _ _ worker D).
Qed.
Print Assumptions run.
