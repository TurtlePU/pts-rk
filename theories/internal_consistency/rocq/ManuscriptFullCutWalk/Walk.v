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
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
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
Record observations (K:bool->formula) X : Type := Observations {
 ordinary:forall mode k, Site.handler K X mode(ManuscriptShiftInduction.Replay.instruction k);
 selected:Site.borrowed K X
}.
Arguments ordinary {_ _} _ _ _.
Arguments selected {_ _} _.

Definition dispatch K X mode (obs:observations K X) op:Site.handler K X mode op.
Proof.
 destruct op;first[exact(ordinary obs mode SubjectTags.sort_case)|exact(ordinary obs mode SubjectTags.variable_case)|
 exact(ordinary obs mode SubjectTags.product_case)|exact(ordinary obs mode SubjectTags.lambda_case)|exact(ordinary obs mode SubjectTags.application_case)|
 exact(ordinary obs mode SubjectTags.conversion_case)|idtac].
 all:apply Replay.ignore;intros G a Z;first[apply TagPackets.not_context|apply TagPackets.not_equality].
Qed.

Theorem visit G K X mode e v s op a ps (obs:observations K X)(D:Site.site G X mode e v s op a ps)
 (P:derives G(History.past K e s)):derives G(Selected.answer(K mode) e(v 0)(v 1)(v 3)s).
Proof.
 eapply(Clauses.dispatch op G mode e v s a ps _ (Site.ambient D)(Site.setup D)(Site.ready D)
 (Site.label D)(Site.key D)(Site.guard D)(Site.tests D)(Site.arity D)(Site.children D)).
 intros J f m action;rewrite Selected.moved.
 exact(Replay.execute _ _ _ mode _ _ _ _ _ _ (Site.move _ _ _ _ _ _ _ _ _ _ _ m D)
 (Donor.history_move _ _ _ _ _ _ m P)(dispatch _ _ mode obs op)(selected obs)action).
Qed.

Theorem clause G K X mode e v s op a cs (obs:observations K X)(x:derives G(subst_formula e X))
 (am:derives G(Inputs.ambient e))(F:derives G(CutBranches.setup e))(D:derives G(CutState.ready Frame.rel mode e v s))
 (P:derives G(History.past K e s))(label:derives G(Eq(RuleGraph.label op a)(v 1)))
 (root:derives G(Eq(pair_term(RuleGraph.label op a)(pair_term(RuleGraph.key op a)cs))(v 0)))
 (children:derives G(fact(e 2)(Succ(e 1))Children[cs;codes(RuleGraph.kids op a)]))
 (guards:derives G(RuleGraph.guard(e 1)(e 2)op a))(tests:derives G(RuleGraph.tests op a)):
 derives G(Selected.answer(K mode) e(v 0)(v 1)(v 3)s).
Proof.
 pose(fee:=and_left _ _ _ F);pose(dim:=and_left _ _ _(and_right _ _ _ fee)).
 pose(raw:=and_left _ _ _(and_right _ _ _ F));pose(dep:=and_left _ _ _(and_right _ _ _(and_right _ _ _ D))).
 eapply(Children.open_list _ _ _ _ _ _ _ _ _ _ _ _ raw dim root children dep).
 intros J f ps m size physical rows;rewrite Selected.moved.
 apply(visit J K X mode(act f e)(act f v)(rn f s)op(act f a)ps obs);[constructor|exact(Donor.history_move _ _ _ _ _ _ m P)].
 - pose proof(m _ x)as ext;rewrite ArithmeticFormulaActions.rename_subst_formula in ext;exact ext.
 - rewrite <-Site.ambient_ren;exact(m _ am).
 - rewrite <-CutBranches.setup_ren;exact(m _ F).
 - exact(CutBranches.moved _ _ _ _ _ _ _ _ m D).
 - pose proof(m _ label)as L;cbn[rename_formula]in L;rewrite CutClause.label_ren in L;exact L.
 - pose proof(m _ root)as R;cbn[rename_formula]in R;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in R.
   eapply ArithmeticEquality.transitivity;[|exact R];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact physical]].
 - pose proof(m _ guards)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd;exact gd.
 - pose proof(m _ tests)as t;unfold RuleGraph.tests in t;rewrite ArithmeticFormulaActions.rename_subst_formula in t;exact t.
 - rewrite <-CutClause.kids_ren,length_map;exact size.
 - intros i idx;rewrite <-CutClause.kids_ren,length_map in idx;destruct(rows i idx)as [r [_ h]].
   rewrite <-CutClause.kids_ren,<-CutPlan.slot_ren;exact(r,h).
Qed.

Definition background X:=And X(And(Inputs.ambient Var)(CutBranches.setup Var)).
Theorem advance K X (obs:observations K X) G e s mode
 (F0:derives G(subst_formula e(background X)))(P:derives G(History.past K e s)):
 derives G(instance 8(History.body K)mode e s Var).
Proof.
 pose(ex:=and_left _ _ _ F0);pose(rest:=and_right _ _ _ F0).
 pose proof(and_left G(subst_formula e(Inputs.ambient Var))(subst_formula e(CutBranches.setup Var))rest)as am;rewrite Inputs.applied in am.
 pose proof(and_right G(subst_formula e(Inputs.ambient Var))(subst_formula e(CutBranches.setup Var))rest)as F;rewrite CutBranches.setup_sub in F.
 rewrite History.inst_body;apply imp_intro;pose(d:=here G(CutState.ready Frame.rel mode e Var s)).
 pose(raw:=and_left _ _ _(and_right _ _ _ F));pose(tree:=and_left _ _ _(and_right _ _ _ d)).
 eapply(CutClause.tree _ _ _ _ _ _ (under _ _ _ raw)tree);intros op J f a cs m lab root ls guards tests;rewrite Selected.moved.
 pose proof(m _ (under _ _ _ F))as fee;rewrite CutBranches.setup_ren in fee.
 pose proof(m _ (under _ _ _ am))as pay;rewrite Site.ambient_ren in pay.
 pose proof(m _ (under _ _ _ ex))as ext;rewrite ArithmeticFormulaActions.rename_subst_formula in ext.
 exact(clause _ _ _ mode _ _ _ _ _ _ obs ext pay fee(CutBranches.moved _ _ _ _ _ _ _ _ m d)
 (Donor.history_move _ _ _ _ _ _ m(under _ _ _ P))lab root ls guards tests).
Qed.

Theorem run G K X mode e v s (small:forall b,bounded(K b))(obs:observations K X)(extra:derives G(subst_formula e X))
 (ambient:derives G(Inputs.ambient e))(setup:derives G(CutBranches.setup e))(fits:CutRequests.fit G e v)
 (request:derives G(CutState.ready Frame.rel mode e v s)):
 derives G(Selected.answer(K mode) e(v 0)(v 1)(v 3)s).
Proof.
 assert(bg:derives G(subst_formula e(background X))).
 { unfold background;cbn[subst_formula];rewrite Inputs.applied,CutBranches.setup_sub;exact(and_intro _ _ _ extra(and_intro _ _ _ ambient setup)). }
 pose(seq:=BoundedWalk.all 8(History.body K)(background X)(fun b=>History.bounded_body _ b small)(advance K X obs)G e bg).
 pose proof(all_elim _ _ s seq)as point;rewrite prop_inst in point.
 pose proof(BoundedWalk.read G 8(History.body K)mode e s v point fits)as apply0;rewrite History.inst_body in apply0.
 exact(imp_elim _ _ _ apply0 request).
Qed.
Print Assumptions run.
