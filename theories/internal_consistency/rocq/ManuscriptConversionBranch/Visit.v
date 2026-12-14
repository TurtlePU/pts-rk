(** Follow the typed child at slot two. Its economic predecessor and the
    predecessor of the receiver's deletion clock serve independent purposes. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptDeletionConversion Require Assemble Case.
From ManuscriptDeletionWalk Require Services.
From ManuscriptPricedErasure Require Price.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedChain Require Reached.
From ManuscriptConversionEntry Require View Entry Rows Facts Join.
From ManuscriptConversionPrice Require Reserve Prices.
From ManuscriptConversionSigned Require Ticket.
From ManuscriptConversionBranch Require Install.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation erase := ManuscriptPricedErasure.Price.height.

Definition children G p a w r d :=
 forall J f, moves G J f -> forall I g, moves J I g -> forall C clock j,
 let pp:=act g(act f p) in let aa:=act g(act f a) in let ww:=act g(act f w) in
 let x:=Assemble.child aa in let v:=View.state ww C clock in
 Reached.site I pp x v -> Step.prices I pp x v (rn g(rn f d)) j ->
 derives I(Reserve.extra v (rn g(rn f r))(rn g(rn f d))j) ->
 derives I(Step.selected pp x v (rn g(rn f d))j).

Definition replay := forall G p a w C z x y r d h j,
 Reached.site G p(View.head a)w -> derives G(Rows.data p a w C z x y) ->
 derives G(Reserve.extra w r d h) -> derives G(Le(a 6)(Double.ceiling j)) ->
 derives G(Ticket.packet(Case.machine p)true(w 1)x y(erase r)j).

Theorem at_site (signed:replay) G p a w r d h
 (site:Reached.site G p(View.head a)w) (price:Step.prices G p(View.head a)w d h)
 (strong:derives G(Reserve.extra w r d h)) (kids:View.kids G p a)
 (solve:children G p a w r d):derives G(Step.selected p(View.head a)w d h).
Proof.
 eapply(Prices.peel G a h _ (Step.original price));intros J f m j pred _ eqkey.
 rewrite Step.selected_ren.
 pose(parent:=View.parent_move _ _ _ _ _ _ m site).
 pose(pr:=Install.price_move _ _ _ _ _ _ _ _ m price).
 pose proof(m _ strong)as res;rewrite Reserve.extra_ren in res.
 eapply(Entry.from_rows J (act f p)(act f a)(act f w) _ parent (View.kids_move _ _ _ _ _ m kids)).
 intros I g mv C z x y clock rows _ reached. rewrite Step.selected_ren.
 pose(top:=View.parent_move _ _ _ _ _ _ mv parent).
 pose(cost:=Install.price_move _ _ _ _ _ _ _ _ mv pr).
 pose proof(mv _ res)as active;rewrite Reserve.extra_ren in active.
 pose(facts:=Facts.read rows).
 pose(cp:=Prices.child_at _ _ _ _ _ _ _ _ _ (Install.raw_at _ _ _ _ top)(Facts.full_left facts)
   cost active(mv _ pred)(Succ((act g(act f w))14))clock).
 pose(ready:=Reserve.same _ _ (View.state(act g(act f w))C clock) _ _ _ _ eq_refl active (mv _ pred)).
 pose(child:=solve J f m I g mv C clock (rn g j) reached cp ready).
 pose(eqpacket:=signed _ _ _ _ _ _ _ _ _ _ _ _ top rows active (mv _ eqkey)).
 eapply(Step.read _ _ _ _ _ _ _ child);intros K u mu q typed paid;rewrite Step.selected_ren.
 pose proof(mu _ rows)as row';rewrite Rows.data_ren in row'.
 pose proof(mu _ active)as ex;rewrite Reserve.extra_ren in ex.
 pose proof(mu _ eqpacket)as eqn;rewrite Ticket.ren in eqn.
 eapply(Install.finish K _ (act u(act g(act f a))) _ (rn u C)(rn u z)(rn u x)(rn u y)q
   (rn u(rn g(rn f r)))(rn u(rn g(rn f d)))(rn u(rn g(rn f h)))(rn u(rn g j))
   (View.parent_move _ _ _ _ _ _ mu top) row' (Install.price_move _ _ _ _ _ _ _ _ mu cost)
   ex (mu _ (mv _ pred)));[exact typed|exact paid|exact eqn].
Qed.
Print Assumptions at_site.
