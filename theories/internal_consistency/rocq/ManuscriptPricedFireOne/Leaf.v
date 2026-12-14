(** A physical flag-one application whose processed operator is a single
    conversion over an abstraction. The body leaf is named by slot five
    of that very underlying abstraction certificate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedGeneration Require Source State.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedOneConversion Require GenerationExact SourceExact Pinned.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition literal a t A0 ca cb A b B k ep:=GenerationExact.shape(Exposure.call a t)A0 ca cb A b B k ep.
Definition leaf k kind tail:=Eq k(unary(Leaves.tag kind)tail).
Lemma literal_ren a t A0 ca cb A b B k ep f:rename_formula f(literal a t A0 ca cb A b B k ep)=
 literal(act f a)(act f t)(rn f A0)(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)(rn f ep).
Proof. apply GenerationExact.shape_ren. Qed.
Lemma leaf_ren k kind tail f:rename_formula f(leaf k kind tail)=leaf(rn f k)kind(rn f tail).
Proof. unfold leaf;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition packet e a t d W H K B k:=let z:=AtApplication.pool e a in
 Pinned.packet(Exposure.source e a d)(Exposure.call a t)W H K z(State.bill z)B k.
Lemma packet_ren e a t d W H K B k f:rename_formula f(packet e a t d W H K B k)=
 packet(act f e)(act f a)(act f t)(act f d)(rn f W)(rn f H)(rn f K)(rn f B)(rn f k).
Proof. unfold packet;rewrite Pinned.packet_ren,State.bill_ren;reflexivity. Qed.
Lemma selected G e a t d W P H K B k kind tail
 (frame:Frame.input G e a t)(head:Exposure.exposed G t d)(world:Receiver.worlds G W P H K)
 (chosen:derives G(packet e a t d W H K B k))(tag:derives G(leaf k kind tail)):
 derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 eapply(Pinned.read _ _ _ _ _ _ _ _ _ _ _ chosen);intros J f m v rows code family.
 rewrite AtApplication.result_ren.
 pose proof(m _ tag)as short;rewrite leaf_ren in short.
 exact(Selected.leaf J(act f e)(act f a)(act f t)(act f d)(rn f W)(rn f P)(rn f H)(rn f K)v kind(rn f tail)
 (Frame.move _ _ _ _ _ _ m frame)(Exposure.move _ _ _ _ _ m head)(Models.move _ _ _ _ _ _ _ _ _ m world)
 rows(transitivity _ _ _ _ code short)).
Qed.
Lemma exposed G e a t d A0 ca cb A b B k ep kind tail
 (frame:Frame.input G e a t)(head:Exposure.exposed G t d)
 (key:derives G(literal a t A0 ca cb A b B k ep))(tag:derives G(leaf k kind tail)):
 derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 pose(M:=Frame.models frame);pose(site:=Frame.fired frame).
 pose(orig:=HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site).
 pose(price:=Frame.prices _ _ _ _ frame).
 pose(bank:=Frame.bank e).
 pose(operator:=TypedCap.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Frame.operator frame)(Exposure.full head)(Exposure.marks head)).
 eapply(SourceExact.from_children G (Exposure.source e a d)(Exposure.call a t)bank bank(e 2)(e 3)(AtApplication.pool e a)
 A0 ca cb A b B k ep _ (Settings.raw _ _ M)
 (Frame.at_bank _ _ _ _ _ _ _ _ _ _ M operator)
 (Frame.at_bank _ _ _ _ _ _ _ _ _ _ M(Frame.operand frame))
 (Settings.original _ _ M _ _(orig 0 _ _ eq_refl))(Settings.original _ _ M _ _(orig 1 _ _ eq_refl))
 (Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 20 _ eq_refl price)
 (Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 21 _ eq_refl price)
 (Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 16 _ eq_refl price)key).
 intros J f m P H K W _ _ _ dest result;rewrite AtApplication.result_ren.
 pose proof(m _ tag)as short;rewrite leaf_ren in short.
 exact(selected J(act f e)(act f a)(act f t)(act f d)W P H K(rn f B)(rn f k)kind(rn f tail)
 (Frame.move _ _ _ _ _ _ m frame)(Exposure.move _ _ _ _ _ m head)dest result short).
Qed.
Theorem from_hit G e a t A0 ca cb A b B k ep kind tail (frame:Frame.input G e a t)
 (key:derives G(literal a t A0 ca cb A b B k ep))(tag:derives G(leaf k kind tail)):
 derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 eapply(Exposure.open_site G e a t _ frame);intros J f m d head;rewrite AtApplication.result_ren.
 pose proof(m _ key)as code;rewrite literal_ren in code.
 pose proof(m _ tag)as short;rewrite leaf_ren in short.
 exact(exposed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Frame.move _ _ _ _ _ _ m frame)head code short).
Qed.
Print Assumptions from_hit.
