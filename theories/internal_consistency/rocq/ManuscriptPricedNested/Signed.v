(** The parent's forward subject path uses the two actual child paths
    and the physical flag-one row independently of the body's layout. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedSubjectSite Require Subject.
From ManuscriptPricedFire Require Frame.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedPositive Require Guards.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma forward G e a t d (frame:ManuscriptPricedFire.Frame.input G e a t)(op:derives G(Guards.operator_input e a t d)):
 derives G(ManuscriptPricedSubjectSite.Subject.result e a(d 9)(t 13)(t 6)).
Proof.
 pose(M:=ManuscriptPricedFire.Frame.models frame).
 exact(ManuscriptPricedSubjectSite.Subject.from_hit G e a(ManuscriptPricedFire.Frame.bank e)(ManuscriptPricedFire.Frame.bank e)
  (t 0)(t 1)(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)(t 8)(t 9)(t 10)(t 11)(t 12)
  (d 9)(d 10)(t 13)(t 14)(d 11)(t 15)M(ManuscriptPricedFire.Frame.funding frame)(ManuscriptPricedFire.Frame.fired frame)
  (ManuscriptPricedFire.Frame.at_bank _ _ _ _ _ _ _ _ _ _ M(ManuscriptPricedFire.Frame.operator frame))
  (ManuscriptPricedFire.Frame.at_bank _ _ _ _ _ _ _ _ _ _ M(ManuscriptPricedFire.Frame.operand frame))
  (and_left _ _ _ op)(ManuscriptPricedFire.Frame.path frame)(and_right _ _ _ op)(ManuscriptPricedFire.Frame.edge_price frame)).
Qed.
Lemma finish G (signed:bool) e a t d (input:derives G(Matrix.input e a t))
 (typing:derives G(AtApplication.result e a(t 6)(t 7))):derives G(Guards.conclusion signed e a t d).
Proof.
 destruct signed;[apply imp_intro|exact typing].
 apply and_intro;[apply under;exact typing|].
 apply(forward _ e a t d (Matrix.unpack _ _ _ _(under _ _ _ input)));apply here.
Qed.
Print Assumptions finish.
