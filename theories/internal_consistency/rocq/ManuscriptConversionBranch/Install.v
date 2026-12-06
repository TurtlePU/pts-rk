(** The child and the transformed signed equality may choose different keys.
    Install those two exact witnesses in the parent's conversion certificate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptDeletionWalk Require Services.
From ManuscriptDeletionConversion Require Case Assemble.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptRetainedChain Require Reached.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptPricedErasure Require Price.
From ManuscriptPricedLift Require Profile.
From ManuscriptConversionEntry Require View Rows Facts Join.
From ManuscriptConversionPrice Require Reserve Prices.
From ManuscriptConversionSigned Require Ticket.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation erase := ManuscriptPricedErasure.Price.height.
Local Abbreviation head := View.head.

Lemma price_move G J f p a w d h (m:moves G J f) (price:Step.prices G p (head a) w d h) :
 Step.prices J (act f p) (head (act f a)) (act f w) (rn f d) (rn f h).
Proof.
 destruct (Step.move _ _ _ _ _ _ _ _ m price) as [caps operand key workspace write_room].
 constructor; assumption.
Qed.

Definition raw_at G p a w (site:Reached.site G p (head a) w) :=
 LookupBanks.model_at (Services.raw_banks _ p (Reached.fixed site)) 10 ltac:(cbn;tauto).

Lemma put G p a w C z x y q e r d h j
 (site:Reached.site G p(head a)w) (rows:derives G(Rows.data p a w C z x y))
 (pr:Step.prices G p(head a)w d h) (strong:derives G(Reserve.extra w r d h))
 (pred:derives G(Eq h(Succ j)))
 (typed:derives G(Join.child p a w C q))
 (chosen:derives G(Le q(Double.ceiling(ManuscriptRetainedBudget.Budget.height d j))))
 (eqn:derives G(fact(p 15)(Succ(p 14))Tree[w 1;e;x;y]))
 (paid:derives G(Le e(Profile.limit(erase r)j))) :
 derives G(Step.selected p(head a)w d h).
Proof.
 pose(fee:=Prices.rebuild _ _ _ _ _ _ _ _ _ _ _ (raw_at _ _ _ _ site)
   (Facts.full_left(Facts.read rows))pr strong pred chosen paid).
 eapply Step.put;[|exact fee].
 exact(Join.write _ _ _ _ _ _ _ _ q e site rows typed eqn (transitive _ _ _ _ fee(Step.write_room pr))).
Qed.

Lemma finish G p a w C z x y q r d h j
 (site:Reached.site G p(head a)w) (rows:derives G(Rows.data p a w C z x y))
 (pr:Step.prices G p(head a)w d h) (strong:derives G(Reserve.extra w r d h))
 (pred:derives G(Eq h(Succ j))) (typed:derives G(Join.child p a w C q))
 (chosen:derives G(Le q(Double.ceiling(ManuscriptRetainedBudget.Budget.height d j))))
 (eqn:derives G(Ticket.packet(Case.machine p)true(w 1)x y(erase r)j)) :
 derives G(Step.selected p(head a)w d h).
Proof.
 eapply (Ticket.read _ _ _ _ _ _ _ _ _ eqn); intros J f m e paid signed.
 rewrite Step.selected_ren.
 pose proof(m _ rows)as data;rewrite Rows.data_ren in data.
 pose proof(m _ strong)as held;rewrite Reserve.extra_ren in held.
 pose proof(m _ typed)as child; unfold Join.child in child;rewrite ManuscriptOperandWeakening.Result.pair_ren in child.
 eapply (put J (act f p)(act f a)(act f w)(rn f C)(rn f z)(rn f x)(rn f y)(rn f q)e
   (rn f r)(rn f d)(rn f h)(rn f j) (View.parent_move _ _ _ _ _ _ m site) data
   (price_move _ _ _ _ _ _ _ _ m pr) held (m _ pred) child (m _ chosen));[exact signed|exact paid].
Qed.
Print Assumptions put.
