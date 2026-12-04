(** Normalize the special initial request and open every other request in
    place. The tape returned in the initial case is the constructed root tape. *)
From Stdlib Require Import List.
From ManuscriptFundedVisit Require Live.
From ManuscriptFundedEntrance Require Root Original.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFormationGraph Require CutFrames CutCodomain CutRequests CutBranches CutState RuleGraph CutClause.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Lemma under_use G A mode e j y seed Z (visit:Live.use G mode e j y seed Z):
 Live.use(A::G)mode e j y seed Z.
Proof. intros J f m;apply(visit J f);intros p d;exact(m _ (under _ _ _ d)). Qed.

Lemma anchor_at e t j y seed:RoundLogic.call CutCodomain.start[t;j;y;seed]e=CutCodomain.anchor e t j y seed.
Proof. unfold RoundLogic.call,CutCodomain.start;rewrite CutCodomain.anchor_sub;reflexivity. Qed.

Theorem from_ready G mode e v s n g Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (ready:derives G(CutState.ready Frame.rel mode e v s))(data:derives G(Original.data e n g))
 (use:Live.use G mode e(v 1)(v 3)(v 6)Z):derives G Z.
Proof.
 pose(open:=and_left _ _ _ ready).
 destruct mode.
 - clearbody open;change(derives G(Or(RoundLogic.call CutCodomain.start[v 4;v 1;v 3;v 6]e)
                          (RoundLogic.call(Frame.opened true)[v 4;v 1;v 3;v 6]e)))in open.
   eapply or_elim;[exact open| |].
   + rewrite anchor_at;pose proof(here G(CutCodomain.anchor e(v 4)(v 1)(v 3)(v 6)))as anchor.
     pose(family:=and_left _ _ _(and_right _ _ _ ready)).
     pose(root:=Root.at_anchor _ e(under _ _ _ geo)(under _ _ _ setup)n g(v 0)(v 4)(v 1)(v 3)(v 6)
       (under _ _ _ data)(under _ _ _ family)anchor).
     exact(Live.read _ true e(Root.tape e)(v 1)(v 3)(v 6)Z root(under_use _ _ _ _ _ _ _ _ use)).
   + exact(Live.read _ true e(v 4)(v 1)(v 3)(v 6)Z(here _ _)(under_use _ _ _ _ _ _ _ _ use)).
 - exact(Live.read _ false e(v 4)(v 1)(v 3)(v 6)Z open use).
Qed.

Lemma relabel G mode e w j old y (eq:derives G(Eq j old))(syntax:derives G(CutFrames.syntax mode e w old y)):
 derives G(CutFrames.syntax mode e w j y).
Proof.
 unfold CutFrames.syntax in *;eapply or_elim;[exact syntax| |].
 - apply or_left;apply and_intro;[eapply ArithmeticEquality.transitivity;[apply under,eq|exact(and_left _ _ _(here _ _))]|].
   exact(and_right _ _ _(here _ _)).
 - eapply or_elim;[apply here| |];[apply or_right,or_left|apply or_right,or_right].
 all:apply and_intro;[eapply ArithmeticEquality.transitivity;[do 2 apply under;exact eq|exact(and_left _ _ _(here _ _))]|exact(and_right _ _ _(here _ _))].
Qed.
Theorem at_label G mode e v s n g k a Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (ready:derives G(CutState.ready Frame.rel mode e v s))(data:derives G(Original.data e n g))
 (same:derives G(Eq(RuleGraph.label k a)(v 1)))
 (use:forall J f,mv G J f->forall tape w m,
  (forall i,i<19->derives J(Le(w i)(rn f(e 0))))->
  derives J(CutFrames.traces mode(act f e)w tape(rn f(v 6)))->
  derives J(CutFrames.syntax mode(act f e)w(RuleGraph.label k(act f a))(rn f(v 3)))->
  derives J(fact(rn f(e 6))(Succ(rn f(e 5)))Natural[w 2;m])->
  derives J(fact(rn f(e 6))(Succ(rn f(e 5)))Context[m;w 3])->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(from_ready G mode e v s n g Z setup geo ready data).
 intros J f m tape w d fit trace syn num ctx;apply(use J f m tape w d fit trace);[|exact num|exact ctx].
 pose proof(m _ same)as eq;cbn [rename_formula]in eq;rewrite CutClause.label_ren in eq.
 exact(relabel _ _ _ _ _ _ _ eq syn).
Qed.
Print Assumptions from_ready.
Print Assumptions at_label.
