(** Assemble the two input ledgers and the physical flag-one row without
    charging their read-only checker widths to the parent application. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPricedLabels Require Outputs.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptPricedPrincipal Require LeafReturn.
From ManuscriptPricedReturn Require AtApplication Heights.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptPricedFire Require Frame Exposure Selected Bills.
From ManuscriptPricedFireBody Require Account.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q:=Double.ceiling.
Definition data(a t d v:env):=LeafReturn.registers a(d 0)(v 1)(v 3)(d 1)(d 4)(v 0)(v 2)
 (Selected.argkey a t d v)(t 4)(t 5)(t 6)(t 7).
Local Ltac part h i :=
 lazymatch i with O=>exact(and_left _ _ _ h)
 | S ?k=>let tail:=constr:(and_right _ _ _ h) in part tail k end.
Definition label(d:env):=SubjectTags.grades(d 2)(d 3).
Definition link(e a t d v:env):=let r:=data a t d v in
 DegreeProgram.link(e 16)(e 17)(Succ(e 4))(TypingProgram.lam(r 3)(r 6))(TypingProgram.lam(label d)(r 7))
 (r 11)(r 12)(r 13)(r 14)(Succ Zero).
Lemma fired G e a t d v(s:Frame.input G e a t)(head:Exposure.exposed G t d):derives G(link e a t d v).
Proof.
 pose(flag:=HitTyping.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Frame.fired s)).
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ(e 4);t 2;t 3;t 4;t 5;t 6;t 7;Succ Zero]);[|exact flag].
 repeat split;first[exact(Exposure.full head)|exact(Exposure.marks head)|apply eq_reflexivity|exact tt].
Qed.
Lemma prices G e a t d W P H K v (world:Receiver.worlds G W P H K)
 (packet:derives G(Selected.packet e a t d W H K v)):
 Ledger.inputs G(data a t d v)(Account.operand(AtApplication.pool e a))(Account.operator(AtApplication.pool e a)).
Proof.
 eapply(Outputs.from_fields G W P W H W K (data a t d v)(Heights.scale 27(AtApplication.pool e a))
  (AtApplication.pool e a)world).
 - part packet 0.
 - part packet 1.
 - eapply transitive;[part packet 8|apply Double.mono,Bills.operand,Heights.unit].
 - part packet 7.
 - part packet 17.
Qed.
Lemma active G e a t (s:Frame.input G e a t):derives G(Le(t 4)(Q(AtApplication.pool e a))).
Proof.
 exact(Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 19 _ eq_refl(Frame.prices _ _ _ _ s)).
Qed.
Print Assumptions prices.
