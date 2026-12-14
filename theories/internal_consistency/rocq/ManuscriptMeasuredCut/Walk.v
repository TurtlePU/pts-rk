(** Execute the original sixteen-clause dispatcher with a measured operand.
    The canonical setup is used for picking actions only. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredCut Require Planning Transport.
From ManuscriptFundedStructural Require Moves Envelope.
From ManuscriptFundedFrame Require Frame.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFormationGraph Require CutWalk CutBranches CutPlan CutState CutCollect CutRequests CutClause.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticTypedSourceApplicationRules ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation req := Planning.request.
Local Abbreviation board := Planning.board.
Local Abbreviation extra := (Planning.ambient Var).
Local Abbreviation plan := CutPlan.plan.
Definition consume G mode e v s k a ps Z:=forall J f,mv G J f->
 plan J req mode(act f e)(act f v)(rn f s) k(act f a)(map(rn f)ps)->derives J(rename_formula f Z).

Lemma at_clock G mode e v s k a ps Z t
 (info:derives G(subst_formula e extra))(real:derives G(CutBranches.setup e))
 (state:derives G(CutState.ready req mode e v s))
 (label:derives G(Eq(RuleGraph.label k a)(v 1)))
 (key:derives G(Eq(MeasuredGraft.digit(RuleGraph.label k a)(RuleGraph.key k a)ps)(v 0)))
 (guard:derives G(RuleGraph.guard(e 1)(e 2)k a))(tests:derives G(RuleGraph.tests k a))
 (length_ok:length ps=length(RuleGraph.kids k a))(children:CutPlan.source_children G e v ps(RuleGraph.kids k a))
 (choice:derives G(Planning.choice s t))(use:consume G mode e v s k a ps Z):derives G Z.
Proof.
 rewrite Planning.ambient_at in info;pose(aux:=and_left _ _ _ info).
 pose proof(and_left G (subst_formula(board e)(Inputs.ambient Var)) (subst_formula(board e)(CutBranches.setup Var)) aux)as world.
 pose proof(and_right G (subst_formula(board e)(Inputs.ambient Var)) (subst_formula(board e)(CutBranches.setup Var)) aux)as canonical.
 rewrite Inputs.applied in world;rewrite CutBranches.setup_sub in canonical.
 pose(raw:=and_left _ _ _(and_right _ _ _(and_right _ _ _ real))).
 pose(width:=Workspace.field _ _ _ _ _ 0 raw).
 eapply(Clauses.dispatch k G mode(board e)v(Planning.inflate(e 1)s)a ps Z world canonical
   (Planning.ready _ _ _ _ _ width state)label key guard tests length_ok children).
 intros J f m action;apply(use J f m).
 apply(Transport.plan _ _ _ _ _ (rn f t) _ _ _ (m _ choice)(m _ (and_right _ _ _ info))).
 exact(Moves.plan _ _ _ _ _ _ _ _ _ _ _ _ (Planning.moved e f)(fun i=>eq_refl)(fun i=>eq_refl) action).
Qed.

Theorem adapters:CutWalk.adapters req extra.
Proof.
 intros G mode e v s k a ps Z info real state label key guard tests len children use.
 eapply(Planning.choose G s Z);intros J f m t chosen.
 pose proof(m _ info)as info';rewrite ArithmeticFormulaActions.rename_subst_formula in info'.
 pose proof(m _ real)as real';rewrite CutBranches.setup_ren in real'.
 pose proof(m _ label)as label';cbn[rename_formula]in label';rewrite CutClause.label_ren in label'.
 pose proof(m _ key)as key';cbn[rename_formula]in key';unfold MeasuredGraft.digit,GraftBudget.node in key';rewrite !ArithmeticCallSyntax.pair_rename,
   CutClause.label_ren,CutClause.key_ren,ArithmeticTypedSourceApplicationRules.codes_rename in key'.
 apply(at_clock J mode(act f e)(act f v)(rn f s)k(act f a)(map(rn f)ps)(rename_formula f Z)t
    info' real' (CutBranches.moved _ _ _ _ _ _ _ _ m state)label' key').
 - pose proof(m _ guard)as g;rewrite Envelope.guard_ren in g;exact g.
 - rewrite <-Envelope.tests_ren;apply m,tests.
 - rewrite <-CutClause.kids_ren,!length_map;exact len.
 - rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ m children).
 - exact chosen.
 - intros I g move action;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   exact(use I(fun i=>g(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m move)
     (Moves.twice _ _ _ _ _ _ _ _ _ _ _ action)).
Qed.

Theorem run G mode e v s
 (geometry:derives G(Inputs.ambient(board e)))(canonical:derives G(CutBranches.setup(board e)))
 (height_room:derives G(Le(e 11)(e 0)))(real:derives G(CutBranches.setup e))
 (fit:CutRequests.fit G e v)(state:derives G(CutState.ready req mode e v s)):
 derives G(CutState.answer e(v 3)s).
Proof.
 apply(CutWalk.run G req extra mode e v s Planning.bounded_request adapters);try assumption.
 rewrite Planning.ambient_at. apply and_intro;[|exact height_room].
 change(derives G(And(subst_formula(board e)(Inputs.ambient Var))(subst_formula(board e)(CutBranches.setup Var)))).
 rewrite Inputs.applied,CutBranches.setup_sub;exact(and_intro _ _ _ geometry canonical).
Qed.
Print Assumptions adapters.
Print Assumptions run.
