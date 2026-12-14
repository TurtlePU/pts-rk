(** Dependent elimination in the priced deletion induction. Both calls
    use the same predecessor of the old application key's height. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptDeletionWalk Require Invariant ApplicationData Abstraction Services.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptRetainedChain Require Reached.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptApplicationPrice Require Prices.
From ManuscriptApplicationEntry Require View Entry.
From ManuscriptApplicationJoin Require Join Shell.
From ManuscriptApplicationBranch Require Children.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation head := View.head.
Local Abbreviation child := ApplicationData.child.
Local Abbreviation state := View.state.
Local Abbreviation height := ManuscriptRetainedBudget.Budget.height.

Lemma price_move G J f p a w d h (m:moves G J f) (price:Step.prices G p (head a) w d h) :
 Step.prices J (act f p) (head (act f a)) (act f w) (rn f d) (rn f h).
Proof.
 destruct (Step.move _ _ _ _ _ _ _ _ m price) as [caps operand key workspace write_room].
 constructor; assumption.
Qed.

Local Definition raw_at G p a w (site:Reached.site G p (head a) w) :=
 LookupBanks.model_at (Services.raw_banks _ p (Reached.fixed site)) 10 ltac:(cbn;tauto).

Lemma child_row G p a w t clock fn f q
 (row:derives G (Step.pair (act f p) (act f (child fn a)) (act f (state fn a w t clock)) q)) :
 derives G (Join.child fn (act f p) (act f a) (act f w) (act f t) q).
Proof.
 unfold Step.pair,mapped in row; rewrite !View.state_ren,View.child_ren in row.
 exact row.
Qed.

Lemma combine G p a w t clock r d h j (site:Reached.site G p (head a) w)
 (details:derives G (ApplicationData.details p a w t))
 (price:Step.prices G p (head a) w d h) (extra:derives G (Prices.extra w r d h))
 (pred:derives G (Eq h (Succ j)))
 (chosen:forall fn:bool, derives G (Step.selected p (child fn a) (state fn a w t clock) d j)) :
 derives G (Step.selected p (head a) w d h).
Proof.
 eapply (Children.use_both _ _ _ _ _ _ _ _ _ (chosen true) (chosen false)).
 intros J f m cf cu fn arg fn_price arg_price; rewrite Step.selected_ren.
 pose (parent:=View.parent_move _ _ _ _ _ _ m site).
 pose (pr:=price_move _ _ _ _ _ _ _ _ m price).
 pose proof (m _ details) as wires; rewrite View.details_ren in wires.
 pose proof (m _ extra) as active; rewrite Prices.extra_ren in active.
 pose (fields:=Prices.at_height _ _ _ _ _ _ _ _ _ (raw_at _ _ _ _ parent) wires pr active (m _ pred)).
 pose (key:=Join.key (act f a) (act f t) cf cu).
 pose (paid:=transitive _ _ _ _ (Shell.charge _ _ _ cf cu (height (rn f d) (rn f j)) fields fn_price arg_price)
   (Prices.shell_room _ _ _ _ (m _ pred))).
 apply (Step.put _ _ _ _ _ _ key); [|exact paid].
 exact (Join.write _ _ _ _ _ cf cu (Reached.fixed parent)
  (and_left _ _ _ (and_left _ _ _ (Reached.service parent))) wires (Reached.fits parent)
  (child_row _ _ _ _ _ _ true _ _ fn) (child_row _ _ _ _ _ _ false _ _ arg)
  (transitive _ _ _ _ paid (Step.write_room pr))).
Qed.

Definition children G p a w r d :=
 forall J f, moves G J f -> forall I g, moves J I g -> forall t clock j (fn:bool),
 let pp:=act g (act f p) in let aa:=act g (act f a) in let ww:=act g (act f w) in
 let x:=child fn aa in let v:=state fn aa ww t clock in
 Reached.site I pp x v -> Step.prices I pp x v (rn g (rn f d)) j ->
 derives I (Prices.extra v (rn g (rn f r)) (rn g (rn f d)) j) ->
 derives I (Step.selected pp x v (rn g (rn f d)) j).

Theorem at_site G p a w r d h (site:Reached.site G p (head a) w)
 (price:Step.prices G p (head a) w d h) (extra:derives G (Prices.extra w r d h))
 (kids:View.kids G p a) (raw:View.raw G p a) (solve:children G p a w r d) :
 derives G (Step.selected p (head a) w d h).
Proof.
 eapply (Prices.peel G a h _ (Step.original price)); intros J f m j pred _ _.
 rewrite Step.selected_ren.
 pose (parent:=View.parent_move _ _ _ _ _ _ m site).
 pose (pr:=price_move _ _ _ _ _ _ _ _ m price).
 eapply (Entry.from_rows J (act f p) (act f a) (act f w) _ parent
  (View.kids_move _ _ _ _ _ m kids) (View.raw_move _ _ _ _ _ m raw)).
 intros I g mv t clock wires _ sites; rewrite Step.selected_ren.
 pose (here_parent:=View.parent_move _ _ _ _ _ _ mv parent).
 pose (here_price:=price_move _ _ _ _ _ _ _ _ mv pr).
 pose proof (m _ extra) as ex; rewrite Prices.extra_ren in ex.
 pose proof (mv _ ex) as active; rewrite Prices.extra_ren in active.
 eapply (combine _ _ _ _ _ clock _ _ _ (rn g j) here_parent wires here_price active (mv _ pred)).
 intro fn; eapply (solve J f m I g mv t clock (rn g j) fn (sites fn)).
 - exact (Prices.children_at _ _ _ _ _ _ _ _ _ (raw_at _ _ _ _ here_parent) wires
    here_price active (mv _ pred) fn _ _).
 - exact (Prices.same _ fn _ _ _ _ _ _ _ active (mv _ pred)).
Qed.
Print Assumptions combine.
Print Assumptions at_site.
