(** The payload field is independent of every raw, six, label and trace table.
    Replace it before selecting a proof; keep the funded working credits. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptDeletionWalk Require Invariant Services.
From ManuscriptPassCertificateCost Require Double.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition params (p:env) B tail limit erased (i:nat):=match i with
 |20=>B|33=>tail|34=>limit|35=>erased|_=>p i end.
Lemma fixed p B tail limit erased:Services.fixed(params p B tail limit erased)=Services.fixed p.
Proof. reflexivity. Qed.
Lemma input G p x w B tail limit erased (original:derives G(Invariant.inputs p x w))
 (base:le G B(Double.ceiling(w 14)))(s:le G(w 11)B)(h:le G(w 12)B)(t:le G(w 13)B):
 derives G(Invariant.inputs(params p B tail limit erased)x w).
Proof.
 pose(req:=and_left _ _ _ original);pose(price:=and_right _ _ _ original).
 apply and_intro.
 - apply and_intro;[|exact(and_right _ _ _ req)].
   exact(and_intro _ _ _ (and_left _ _ _(and_left _ _ _ req))(and_intro _ _ _ s(and_intro _ _ _ h t))).
 - exact(and_intro _ _ _ base(and_right _ _ _ price)).
Qed.
