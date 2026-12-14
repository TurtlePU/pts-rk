(** The same firing also has a forward signed subject observation when the
    operator child supplies its forward row and its old-key allowance. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Composition.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedSubjectSite Require Subject.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame.
From ManuscriptPricedFireOne Require Leaf.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition operator_edge(e a t:env)l g ef:=Edge.rows(e 6)(e 7)(a 0)(a 7)(t 2)l g ef.
Definition result(e a t:env)l:=And(AtApplication.result e a(t 6)(t 7))(ManuscriptPricedSubjectSite.Subject.result e a l(t 13)(t 6)).
Theorem from_hit G e a t A0 ca cb A b B k ep kind tail l g ef
 (frame:ManuscriptPricedFire.Frame.input G e a t)(key:derives G(Leaf.literal a t A0 ca cb A b B k ep))
 (tag:derives G(Leaf.leaf k kind tail))(left:derives G(operator_edge e a t l g ef))
 (paid:derives G(Composition.ticket(e 20)(a 9)ef)):derives G(result e a t l).
Proof.
 apply and_intro;[exact(Leaf.from_hit G e a t A0 ca cb A b B k ep kind tail frame key tag)|].
 pose(M:=ManuscriptPricedFire.Frame.models frame).
 exact(ManuscriptPricedSubjectSite.Subject.from_hit G e a(ManuscriptPricedFire.Frame.bank e)(ManuscriptPricedFire.Frame.bank e)(t 0)(t 1)(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)(t 8)(t 9)(t 10)
 (t 11)(t 12)l g(t 13)(t 14)ef(t 15)M(ManuscriptPricedFire.Frame.funding frame)(ManuscriptPricedFire.Frame.fired frame)
 (ManuscriptPricedFire.Frame.at_bank _ _ _ _ _ _ _ _ _ _ M(ManuscriptPricedFire.Frame.operator frame))(ManuscriptPricedFire.Frame.at_bank _ _ _ _ _ _ _ _ _ _ M(ManuscriptPricedFire.Frame.operand frame))
 left(ManuscriptPricedFire.Frame.path frame)paid(ManuscriptPricedFire.Frame.edge_price frame)).
Qed.
Print Assumptions from_hit.
