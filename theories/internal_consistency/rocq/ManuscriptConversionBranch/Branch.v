(** Convert the recursive child's chosen proof with the signed substitution
    of the exact old fourth field, at the same arbitrary cutoff. *)
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptDeletionWalk Require Services.
From ManuscriptDeletionConversion Require Case.
From ManuscriptPricedErasure Require Price.
From ManuscriptRetainedChain Require Reached.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptConversionEntry Require View Rows Facts.
From ManuscriptConversionPrice Require Reserve.
From ManuscriptConversionSigned Require Endpoint.
From ManuscriptConversionBranch Require Install Visit.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.

Lemma transform : Visit.replay.
Proof.
 intros G p a w C z x y r d h j site rows active old_price.
 pose(data:=Facts.read rows).
 pose(raw:=Install.raw_at _ _ _ _ site).
 pose(six:=Services.receiver _ p 0 _ eq_refl (Reached.fixed site)).
 pose(operand_price:=Reserve.erased _ _ _ _ _ _ _ _ _ _ raw six (Facts.operand data) active).
 eapply (ManuscriptConversionSigned.Endpoint.in_frame G (Case.machine p) true
    (w 1)(w 2)z(a 6)(a 9)(a 10)x y(ManuscriptPricedErasure.Price.height r)j).
 - exact(Facts.setup data).
 - exact(Facts.signed data).
 - exact(Facts.active data).
 - exact(Facts.cut_left data).
 - exact(Facts.cut_right data).
 - exact operand_price.
 - exact old_price.
Qed.

Theorem at_site G p a w r d h (site:Reached.site G p(View.head a)w)
 (price:Step.prices G p(View.head a)w d h) (strong:derives G(Reserve.extra w r d h))
 (kids:View.kids G p a) (solve:Visit.children G p a w r d) :
 derives G(Step.selected p(View.head a)w d h).
Proof. exact(Visit.at_site transform G p a w r d h site price strong kids solve). Qed.
Print Assumptions transform.
Print Assumptions at_site.
