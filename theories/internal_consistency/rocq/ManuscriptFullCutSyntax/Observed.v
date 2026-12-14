(** Invert both physical tagger rows at their real keys. A caller supplies
    the smaller substituted wires only at the typing premises displayed by
    these very inversions. Conversion uses slot zero, lambda slots zero and two. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptFullCutSyntax Require Bank Nodes Endpoint.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptShiftNodes Require Node Edges Physical Space.
From ManuscriptShiftInduction Require Emit.
From ManuscriptShiftHandler Require Paired.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(ArithmeticCheckerFacts.model W R(Succ W)).
Local Abbreviation row W H op a ps t m:=(SubjectTags.row(Storage.ceiling W)H(Node.key op a ps)t m).
Lemma frame_move G J f W Q X P k u (m:mv G J f)(base:Bank.frame G(Space.fields W Q)X P k u):
 Bank.frame J(Space.fields(rn f W)(rn f Q))(rn f X)(rn f P)(rn f k)(rn f u).
Proof.
 assert(fields:rn f(Space.fields W Q)=Space.fields(rn f W)(rn f Q))by
  (unfold Space.fields;cbn [rename_term];rewrite !TagPackets.ceiling_ren;reflexivity).
 destruct base as [raw0 room kc uc code];constructor.
 - pose proof(m _ raw0)as r;rewrite model_rename in r;exact r.
 - pose proof(m _ room)as r;cbn [rename_formula]in r;unfold Workspace.price in *;
    rewrite ArithmeticTermTowerBounds.iterate_rename,fields in r;exact r.
 - pose proof(m _ kc)as r;cbn [rename_formula]in r;now rewrite fields in r.
 - pose proof(m _ uc)as r;cbn [rename_formula]in r;now rewrite fields in r.
 - pose proof(m _ code)as r;rewrite fact_rename in r;exact r.
Qed.
Lemma rank_move G J f op a b (m:mv G J f)(s:Nodes.ranks G op a b):Nodes.ranks J op(act f a)(act f b).
Proof. destruct op;cbn [Nodes.ranks Edges.ranks]in *;try exact tt;try exact(m _ s);split;[exact(m _ (fst s))|exact(m _ (snd s))]. Qed.
Lemma row_move G J f W H op a ps t n (m:mv G J f)(s:derives G(row W H op a ps t n)):
 derives J(row(rn f W)(rn f H)op(act f a)(map(rn f)ps)(rn f t)(rn f n)).
Proof.
 pose proof(m _ s)as v;unfold SubjectTags.row in v;rewrite fact_rename in v;cbn [map rename_term]in v;
 unfold Node.key in *;rewrite Emit.digit_ren,TagPackets.ceiling_ren in v;exact v.
Qed.

Theorem run G W R H Q S F X P k u ub op a b ps qs t m y n
 (bank:Bank.frame G(Space.fields W Q)X P k u)(old:derives G(raw W R))(new:derives G(raw Q S))(grow:le G W Q)
 (lguard:derives G(RuleGraph.guard W R(TaggedReplay.instruction op)a))
 (rguard:derives G(RuleGraph.guard Q S(TaggedReplay.instruction op)b))
 (ltags:derives G(SubjectTags.model(Storage.ceiling W)H))(rtags:derives G(SubjectTags.model(Storage.ceiling Q)F))
 (lr:derives G(row W H op a ps t m))(rr:derives G(row Q F op b qs y n))
 (pc:length ps=kids op)(qc:length qs=kids op)(ranks:Nodes.ranks G op a b)
 (at_children:forall J f,mv G J f->forall l r,
   Physical.children J(rn f(Storage.ceiling W))(rn f H)op(map(rn f)ps)l->
   Physical.children J(rn f(Storage.ceiling Q))(rn f F)op(map(rn f)qs)r->
   Nodes.children J(rn f X)(rn f P)(rn f k)(rn f u)(rn f ub)op(act f a)(act f b)l r):
 derives G(Bank.cut X P k u t y).
Proof.
 eapply(Paired.twice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pc qc ltags rtags lr rr);
 intros J f m0 l r lch rch dx dy;rewrite Bank.cut_ren.
 pose proof(m0 _ old)as o;pose proof(m0 _ new)as p;rewrite model_rename in o,p.
 pose proof(m0 _ lguard)as lg;pose proof(m0 _ rguard)as rg;rewrite Envelope.guard_ren in lg,rg.
 exact(Endpoint.at_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (frame_move _ _ _ _ _ _ _ _ _ m0 bank)o p(m0 _ grow)lg rg
  (row_move _ _ _ _ _ _ _ _ _ _ m0 lr)(row_move _ _ _ _ _ _ _ _ _ _ m0 rr)
  dx dy(rank_move _ _ _ _ _ _ m0 ranks)(at_children J f m0 l r lch rch)).
Qed.
Print Assumptions run.
