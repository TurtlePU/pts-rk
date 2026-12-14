(** The selected full-tag observation and the tight measured height belong to the same original proof. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutRequests CutBranches CutPlan CutWalk CutClause RuleGraph MeasuredGraft GraftBudget Children.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
From ManuscriptShiftInduction Require Selected Slots Emit.
From ManuscriptFullCutWalk Require History Site Donor Replay.
From ManuscriptArithmeticDecoration Require SubjectTags.
Require ManuscriptFullCutWalk.Variable ManuscriptFullCutWalk.Endpoint.
From ManuscriptFullCutObserver Require Seal Tables Schema Handler.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedStructural Require Stage.
From ManuscriptPhysicalCutWalk Require Walk Ports Survive.
From ManuscriptFullCutSelected Require AtKey.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump.
From ManuscriptFundedVariable Require Visit CutLookup.
From ManuscriptFundedDepth Require Depth.
Local Abbreviation K:=ManuscriptFullCutObserver.Seal.observer.
Local Abbreviation X:=ManuscriptFullCutObserver.Tables.X.
Local Abbreviation Data:=ManuscriptFullCutWalk.Site.site.
Local Abbreviation lift:=ManuscriptFullCutWalk.Site.move.
Local Abbreviation prior:=ManuscriptFullCutWalk.Donor.history_move.



From ManuscriptAnnotatedRetag Require Tight Plans Account Drive.
From ManuscriptMeasuredCut Require Planning Transport.
From ManuscriptFundedFrame Require Across.
Local Abbreviation req:=Planning.request.
Theorem clause G mode e v s op a cs (x:derives G(subst_formula e X))(info:derives G(Planning.ambient e))
 (F:derives G(CutBranches.setup e))(D:derives G(CutState.ready req mode e v s))
 (P:derives G(Tight.past Tight.obs e s))(label:derives G(Eq(RuleGraph.label op a)(v 1)))
 (root:derives G(Eq(pair_term(RuleGraph.label op a)(pair_term(RuleGraph.key op a)cs))(v 0)))
 (children:derives G(fact(e 2)(Succ(e 1))Children[cs;codes(RuleGraph.kids op a)]))
 (guards:derives G(RuleGraph.guard(e 1)(e 2)op a))(tests:derives G(RuleGraph.tests op a)):
 derives G(Selected.answer(Tight.obs mode) e(v 0)(v 1)(v 3)s).
Proof.
 pose(fee:=and_left _ _ _ F);pose(dim:=and_left _ _ _(and_right _ _ _ fee)).
 pose(raw:=and_left _ _ _(and_right _ _ _ F));pose(dep:=and_left _ _ _(and_right _ _ _(and_right _ _ _ D))).
 eapply(Children.open_list _ _ _ _ _ _ _ _ _ _ _ _ raw dim root children dep).
 intros J f ps m size physical rows;rewrite Selected.moved.
 pose(e':=act f e). pose(V:=act f v). pose(a':=act f a).
 pose proof(m _ F)as real;rewrite CutBranches.setup_ren in real.
 pose(state:=CutBranches.moved _ _ _ _ _ _ _ _ m D).
 pose(hist:=Tight.history_move _ _ _ _ _ m P).
 pose proof(m _ info)as fees;rewrite <-Planning.ambient_at,ArithmeticFormulaActions.rename_subst_formula,Planning.ambient_at in fees.
 pose(aux:=and_left _ _ _ fees). pose proof(and_left J(subst_formula(Planning.board e')(Inputs.ambient Var))
 (subst_formula(Planning.board e')(CutBranches.setup Var))aux)as geo;rewrite Inputs.applied in geo.
 pose proof(and_right J(subst_formula(Planning.board e')(Inputs.ambient Var))
 (subst_formula(Planning.board e')(CutBranches.setup Var))aux)as setup0;rewrite CutBranches.setup_sub in setup0.
 pose(here0:=Planning.ready J mode e' V (rn f s)(Workspace.field _ _ _ _ _ 0(and_left _ _ _(and_right _ _ _(and_right _ _ _ real))))state).
 apply(@Drive.at_job J mode e'(Planning.board e')V(rn f s)(Planning.inflate(e' 1)(rn f s))op a' ps).
 refine(Account.Job _ _ _ _ _ _ _ _ _ _ (fun i=>eq_refl)eq_refl _ real state hist(and_right _ _ _ fees)).
 unfold a',V,e';constructor.
 - pose proof(m _ x)as ext;rewrite ArithmeticFormulaActions.rename_subst_formula,Tables.applied in ext;rewrite Tables.applied;exact ext.
 - exact geo.
 - exact setup0.
 - exact here0.
 - pose proof(m _ label)as L;cbn[rename_formula]in L;rewrite CutClause.label_ren in L;exact L.
 - pose proof(m _ root)as R;cbn[rename_formula]in R;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in R.
   eapply ArithmeticEquality.transitivity;[|exact R];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact physical]].
 - pose proof(m _ guards)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd;exact gd.
 - pose proof(m _ tests)as t;unfold RuleGraph.tests in t;rewrite ArithmeticFormulaActions.rename_subst_formula in t;exact t.
 - rewrite <-CutClause.kids_ren,length_map;exact size.
 - intros i idx;rewrite <-CutClause.kids_ren,length_map in idx;destruct(rows i idx)as [r [_ h]].
   rewrite <-CutClause.kids_ren,<-CutPlan.slot_ren;exact(r,h).
Qed.

Definition background:=And X(And(Planning.ambient Var)(CutBranches.setup Var)).
Theorem advance G e s mode
 (F0:derives G(subst_formula e(background)))(P:derives G(Tight.past Tight.obs e s)):
 derives G(instance 8(Tight.body Tight.obs)mode e s Var).
Proof.
 pose proof(and_left G(subst_formula e X)_ F0)as ex;pose(rest:=and_right _ _ _ F0).
 pose proof(and_left G(subst_formula e(Planning.ambient Var))(subst_formula e(CutBranches.setup Var))rest)as am;rewrite Planning.ambient_at in am.
 pose proof(and_right G(subst_formula e(Planning.ambient Var))(subst_formula e(CutBranches.setup Var))rest)as F;rewrite CutBranches.setup_sub in F.
 rewrite Tight.inst_body;apply imp_intro;pose(d:=here G(CutState.ready req mode e Var s)).
 pose(raw:=and_left _ _ _(and_right _ _ _ F));pose(tree:=and_left _ _ _(and_right _ _ _ d)).
 eapply(CutClause.tree _ _ _ _ _ _ (under _ _ _ raw)tree);intros op J f a cs m lab root ls guards tests;rewrite Selected.moved.
 pose proof(m _ (under _ _ _ F))as fee;rewrite CutBranches.setup_ren in fee.
 pose proof(m _ (under _ _ _ am))as pay;rewrite <-Planning.ambient_at,ArithmeticFormulaActions.rename_subst_formula,Planning.ambient_at in pay.
 pose proof(m _ (under _ _ _ ex))as ext;rewrite ArithmeticFormulaActions.rename_subst_formula in ext.
 exact(clause _ mode _ _ _ _ _ _ ext pay fee(CutBranches.moved _ _ _ _ _ _ _ _ m d)
 (Tight.history_move _ _ _ _ _ m(under _ _ _ P))lab root ls guards tests).
Qed.

Theorem run G mode e v s(extra:derives G(subst_formula e X))
 (ambient:derives G(Planning.ambient e))(setup:derives G(CutBranches.setup e))(fits:CutRequests.fit G e v)
 (request:derives G(CutState.ready req mode e v s)):
 derives G(Selected.answer(Tight.obs mode) e(v 0)(v 1)(v 3)s).
Proof.
 assert(bg:derives G(subst_formula e(background))).
 { unfold background;cbn[subst_formula];rewrite Planning.ambient_at,CutBranches.setup_sub;exact(and_intro _ _ _ extra(and_intro _ _ _ ambient setup)). }
 pose(seq:=BoundedWalk.all 8(Tight.body Tight.obs)(background)(fun b=>Tight.bounded_body _ b Tight.obs_small)(advance)G e bg).
 pose proof(all_elim _ _ s seq)as point;rewrite prop_inst in point.
 pose proof(BoundedWalk.read G 8(Tight.body Tight.obs)mode e s v point fits)as apply0;rewrite Tight.inst_body in apply0.
 exact(imp_elim _ _ _ apply0 request).
Qed.
Print Assumptions run.
