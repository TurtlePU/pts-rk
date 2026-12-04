(** Select one field from both genuine product erasures. The midpoint
    comes from the signed product row lifted over the closed selector. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation
 ArithmeticModelCarrier ArithmeticDiscreteOrder.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From AgreementIntegration Require Import AgreementProductView AgreementProductSelectors
 AgreementProjectedRows AgreementSelectorScope AgreementChurchSelector AgreementApplicationResult.
From AgreementIntegration Require AgreementRebase.
From ManuscriptProjectionCost Require Projected.
From ManuscriptPricedLift Require Endpoint Packet.
From ManuscriptHitPricedProjection Require Selectors Join.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptPassCertificateCost Require Double.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q := Double.ceiling.
Theorem selected G p n a b c d A B C D L U e v w (f:field_id) g h
 (S:supply G p)
 (left:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)
 (right:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (path:derives G(signed(p 0)(p 1)n e(church v)(church w)))
 (old:derives G(Le e(Q h)))(vl:Projected.fits G(Q g)v)(vr:Projected.fits G(Q g)w):
 derives G(Sites.answer(p 11)(p 12)(Q(Join.height g h)) n (selected_value v f)(selected_value w f)).
Proof.
 pose(inc:=transitive _ _ _ _ (include_small _ _ S)(include_large _ _ S)).
 pose(path':=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (original _ _ S)(large _ _ S)
    inc(source _ _ S)(lifted _ _ S)(reflexive _ _)path).
 assert(sc:derives G(AgreementApplicationResult.scope(p 7)(p 6)n(selector f))).
 { eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (include_large _ _ S)(small _ _ S)(large _ _ S)).
   eapply(AgreementSelectorScope.side_scope G (p 4)(p 5)(Add(p 0)(p 2))n Zero Zero Zero f (small _ _ S));[|exact(allocate _ _ S)|exact(digits _ _ S)].
   intros [|[|[|[|[|i]]]]];try apply zero.
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 (domain_row _ _ _ _ _ _ _ _ _ _ _ _ left))|apply ArithmeticAdditionCancellation.extend_right]. }
 pose(middle:=Endpoint.lift G Packet.left (p 0)(p 8)(p 7)(p 6)(p 9)(p 10)
   (selector f)n e(church v)(church w)(Join.side_height g)h
   (lifted _ _ S)(compared _ _ S)(large _ _ S)(included _ _ S)
   (original_room _ _ S f)(application_room _ _ S f)sc path'(Selectors.side G f g)old).
 pose(l:=Projected.evaluate _ _ _ _ _ _ _ _ _ f S left).
 pose(r:=Projected.evaluate _ _ _ _ _ _ _ _ _ f S right).
 pose(bl:=Selectors.evaluated G f v g vl);pose(br:=Selectors.evaluated G f w g vr).
 rewrite Selectors.uniform in bl,br.
 exact(Join.write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (compared _ _ S)(final _ _ S)(join_room _ _ S)
    l bl middle br r).
Qed.
Print Assumptions selected.
