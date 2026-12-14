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
From ManuscriptFullCutWalk Require Site Walk.
From ManuscriptShiftInduction Require Selected.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftHandler Require Handler.

Definition observed (cut:formula)(mode:bool):formula:=if mode then cut else Schema.K.
Lemma bounded_observed cut (small:bounded cut):forall mode,bounded(observed cut mode).
Proof. intros [];[exact small|exact Schema.bounded_K]. Qed.

(** Install all six checked weakening handlers once. X may carry the
    independently funded raw model used for substitution on full subjects. *)
Definition install cut X
 (models:forall G e,derives G(subst_formula e X)->derives G(subst_formula e Models.X))
 (nodes:forall k,Site.handler (observed cut) X true(ManuscriptShiftInduction.Replay.instruction k))
 (variable:Site.borrowed (observed cut) X):ManuscriptFullCutWalk.Walk.observations(observed cut)X.
Proof.
 constructor;[|exact variable];intros [] k;[exact(nodes k)|].
 intros G e v s a ps b t D;apply(Handler.at_rule k G e v s a ps b t).
 constructor;first[exact(models _ _ (Site.extra D))|exact(Site.ambient D)|exact(Site.setup D)|exact(Site.ready D)|
 exact(Site.label D)|exact(Site.key D)|exact(Site.guard D)|exact(Site.tests D)|exact(Site.arity D)|exact(Site.children D)].
Qed.

Theorem at_charge G K X mode e v (small:forall b,bounded(K b))(observe:ManuscriptFullCutWalk.Walk.observations K X)
 (extra:derives G(subst_formula e X))(ambient:derives G(Inputs.ambient e))(setup:derives G(CutBranches.setup e))
 (fits:CutRequests.fit G e v)(frame:derives G(CutRequests.match_frame Frame.rel mode e(v 4)(v 1)(v 3)(v 6)))
 (tree:derives G(fact(e 2)(Succ(e 1))Tree[v 0;v 1]))(depth:derives G(Depth.tree(e 3)(e 4)(v 0)(v 2)))
 (seed:derives G(CutState.stored e(v 6)(v 5)(v 7)))(cap:le G(CutState.charge mode e v)(e 8)):
 derives G(Selected.answer(K mode)e(v 0)(v 1)(v 3)(CutState.charge mode e v)).
Proof. apply(ManuscriptFullCutWalk.Walk.run G K X mode e v _ small observe extra ambient setup fits).
 exact(and_intro _ _ _ frame(and_intro _ _ _ tree(and_intro _ _ _ depth(and_intro _ _ _ seed(and_intro _ _ _ (reflexive _ _)cap))))).
Qed.
Print Assumptions install.
Print Assumptions at_charge.
