(** Give positive descent the two processed child pairs and the new parent
    pair at the original classifier. All three are in its prescribed tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping Principal.
From ManuscriptPricedFire Require Frame.
From ManuscriptPricedReturn Require AtApplication Judgment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Definition packet e a (t:env):=HitTyping.packet e a(t 2)(t 3)(t 4)(t 5)(t 6)(t 7).
Lemma packet_ren e a t f:rename_formula f(packet e a t)=packet(act f e)(act f a)(act f t).
Proof. unfold packet,HitTyping.packet;rewrite locals_ren;cbn [map];rewrite Principal.product_ren;reflexivity. Qed.

Theorem join G e a t (frame:ManuscriptPricedFire.Frame.input G e a t)
 (parent:derives G(AtApplication.result e a(t 6)(t 7))):derives G(packet e a t).
Proof.
 eapply (Judgment.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent).
 intros J f m q ticket pair; rewrite packet_ren.
 pose (site:=ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m frame).
 exact (HitTyping.put J (act f e)(act f a) _ _ _ _ _ _ (rn f(t 11))(rn f(t 12)) q (rn f(a 14))
   (and_intro _ _ _ (ManuscriptPricedFire.Frame.operator site)
     (and_intro _ _ _ (ManuscriptPricedFire.Frame.operand site) pair))).
Qed.
Print Assumptions join.
