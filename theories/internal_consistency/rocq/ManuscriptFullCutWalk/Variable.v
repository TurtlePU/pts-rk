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
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
From ManuscriptShiftInduction Require Selected Slots Emit Replay.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptFullCutWalk Require Site.
From ManuscriptFundedVariable Require Visit Hit.
From ManuscriptFundedVisit Require Visit.
From ManuscriptFundedStructural Require Stage.
From ManuscriptErasureSubstitute Require VariableView.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionVariableValues ArithmeticIndexBump.

(** Reopen the actual request. Two moves open the root numerals and the
    current tape respectively. The caller retains access to its donor key. *)
Theorem at_site G X e v s a ps Z (D:Site.site G X true e v s RuleGraph.variable a ps)
 (use:forall J f, mv G J f -> forall n g L l, mv J L l ->
 forall tape w m,
 Stage.data L RuleGraph.variable true (act l(act f e))(act l(act f v))(rn l(rn f s))
 (act l(act f a))(map(rn l)(map(rn f)ps))(rn l n)(rn l g)tape w m ->
 derives L(rename_formula l(rename_formula f Z))):derives G Z.
Proof.
 pose(am:=Site.ambient D).
 eapply(Inputs.read G e Z(and_right _ _ _(and_right _ _ _ am))).
 intros J f mv0 n g roots.
 pose(d:=Site.move _ _ _ _ _ _ _ _ _ _ _ mv0 D).
 eapply(ManuscriptFundedVisit.Visit.at_label J true _ _ _ n g RuleGraph.variable _ _
  (Site.setup d)(and_left _ _ _(Site.ambient d))(Site.ready d)roots(Site.label d)).
 intros L l mv1 tape w m fit trace syntax num ctx.
 pose(d':=Site.move _ _ _ _ _ _ _ _ _ _ _ mv1 d).
 apply(use J f mv0 n g L l mv1 tape w m).
 constructor;first[exact(Site.setup d')|exact(and_left _ _ _(Site.ambient d'))|exact(Site.ready d')|
 rewrite <-ManuscriptFundedSource.Site.original_ren;exact(mv1 _ roots)|
 exact(and_left _ _ _(and_right _ _ _(Site.ambient d')))|exact fit|exact trace|exact syntax|exact num|exact ctx|
 exact(Site.guard d')|exact(Site.children d')].
Qed.

Local Abbreviation var := (unary TVar).
Local Abbreviation original := ManuscriptFundedVariable.Visit.number.
Local Abbreviation subject := ManuscriptFundedVariable.Visit.subject.

(** Three exhaustive physical alternatives. In the equal-index case both
    zero-cutoff offsets refer to the original operand and its classifier. *)
Theorem cases G e v s a ps n g tape w m Z
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit:forall J f,mv G J f -> derives J(Eq(rn f(a 5))(rn f(w 5))) ->
 derives J(CutSpine.act_term false(act f e)Zero(rn f(w 5))(rn f(e 16))(rn f(w 4))) ->
 derives J(CutSpine.act_term false(act f e)Zero(rn f(w 5))(rn f(e 14))(rn f(w 17))) ->
 derives J(rename_formula f Z))
 (survive:forall J f,mv G J f -> forall code index,
 derives J(ArithmeticIndexBump.bump(rn f(w 5))index(rn f(a 5))) ->
 derives J(Eq(rn f(w 16))(var code)) ->
 derives J(fact(rn f(e 6))(Succ(rn f(e 5))) Natural[code;index]) ->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(VariableView.cases G(e 5)(e 6)(w 5)(w 4)(a 4)(a 5)(w 16)Z(Stage.dest D)(original D)(subject D)).
 - intros J f mv0 lo. pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
   refine(survive J f mv0 _ _ _ _ (original d)).
   + apply or_left,and_intro;[exact lo|apply eq_reflexivity].
   + exact(ArithmeticSubstitutionVariableValues.below_value _ _ _ _ _ _ _ _ (Stage.dest d)(original d)lo(subject d)).
 - intros J f mv0 eq0. pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
   pose(rows:=Hit.offsets _ _ _ _ _ _ _ _ _ _ _ d eq0).
   exact(hit J f mv0 eq0(and_left _ _ _ rows)(and_right _ _ _ rows)).
 - intros J f mv0 code index eq0 hi idx. pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
   pose(num:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ eq0)(original d)).
   refine(survive J f mv0 code index _ _ idx).
   + apply or_right,and_intro;[exact hi|exact(ArithmeticEquality.symmetry _ _ _ eq0)].
   + exact(ArithmeticSubstitutionVariableValues.above_value _ _ _ _ _ _ _ _ _ (Stage.dest d)num idx hi(subject d)).
Qed.
Print Assumptions at_site.
Print Assumptions cases.
