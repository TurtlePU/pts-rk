(** Close the bare codomain from the real shifted signed row. The fresh
    application has both beta leaves in the receiver. Only the single
    signed shift is consumed from the external shift construction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticScopeConstructors ArithmeticModelCarrier.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult AgreementProductView AgreementProjectedRows
 AgreementSelectorPath AgreementSymbolicProjection AgreementRebase AgreementOpenAbstraction AgreementOpenedCodomain AgreementWitnessJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From AgreementIntegration Require Import AgreementOpeningFrame.
From ManuscriptSignedShift Require ShiftFrame.
From ManuscriptProjectionCost Require Projected Prices Graft ShiftBody OpenBody Join.
From ManuscriptUntaggedEquality Require Sites.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
From ManuscriptProjectionCost Require Bare.
From ManuscriptHitPricedProjection Require Field Join OpenLeaf OpenJoin Shift.
From ManuscriptPricedLift Require Endpoint Packet Profile.
From ManuscriptPricedJoin Require Pair.
From ManuscriptPassCertificateCost Require Double.
Local Abbreviation Q0:=Double.ceiling.
Local Abbreviation rn:=rename_term.
Lemma application G V H R W X Y n s t side d h
 (src:derives G(TypingProgram.model V R(Succ W)H))(dst:derives G(TypingProgram.model X R(Succ W)Y))(raw:derives G(model W R(Succ W)))
 (le:derives G(Le V X))(orig:derives G(Le(Workspace.price(Add V side))W))
 (room:derives G(Le(receiver(capacity(Workspace.price(Add V side))V))X))
 (sc:derives G(scope R W n side))(fee:derives G(Le side(Q0 d)))(input:derives G(Sites.answer V H (Q0 h) n s t)):
 derives G(Sites.answer X Y(Profile.limit d h)n(ap s side)(ap t side)).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ input);intros J f e mv cap edge.
 pose proof(mv _ src)as A;pose proof(mv _ dst)as B;rewrite model_ren in A,B;pose proof(mv _ raw)as C;rewrite model_rename in C.
 pose proof(mv _ orig)as D;pose proof(mv _ room)as E;cbn [rename_formula] in D,E;rewrite receiver_ren,cap_ren,price_ren in E;rewrite price_ren in D.
 pose proof(mv _ sc)as F;unfold scope in F;rewrite fact_rename in F.
 rewrite Sites.answer_ren;unfold ap;rewrite !ArithmeticBinaryConstructors.binary_rename.
 exact(Endpoint.lift J Packet.left _ _ _ _ _ _ _ (rn f n)e(rn f s)(rn f t)(rn f d)(rn f h)
 A B C (mv _ le) D E F edge (mv _ fee)cap).
Qed.
Theorem codomain G p q n a b c d A B C D L U v w g b0 (h:supply G p)(o:opening G p q)
 (left:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)(right:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (ly:derives G(Le(v 12)(Q0 g)))(ry:derives G(Le(w 12)(Q0 g)))
 (path:derives G(Sites.answer(p 11)(p 12)(Q0 b0)n(lam dummy(v 10))(lam dummy(w 10)))):
 derives G(Sites.answer(q 13)(q 14)(Q0(Join.height g(Succ b0)))(Succ n)(v 10)(w 10)).
Proof.
 pose(F:=shift_setup _ _ _ o);pose(raw:=opening_raw _ _ _ o);pose(app:=AgreementOpeningFrame.application _ _ _ o).
 pose(outer:=transitive _ _ _ _ (ShiftFrame.old_final _ _ F)(raw_room _ _ _ o)).
 pose(leaf:=fun x y (r:derives G(Sites.answer(p 9)(p 10)(Q0(Join.side_height g))(Succ n)x y))=>
 Bare.rebase _ _ _ _ _ _ _ _ _ _ _ _ _ (large _ _ h)raw outer(compared _ _ h)app(beta_room _ _ _ o)r).
 pose(l:=leaf _ _(OpenLeaf.endpoint _ _ _ _ _ _ _ _ _ _ h left ly));pose(r:=leaf _ _(OpenLeaf.endpoint _ _ _ _ _ _ _ _ _ _ h right ry)).
 pose(m:=Shift.shifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h o left right path).
 pose(mid:=Bare.rebase _ _ _ _ _ _ _ _ _ _ _ _ _ (ShiftFrame.target_raw _ _ F)raw(raw_room _ _ _ o)(ShiftFrame.target_six _ _ F)(shifted_copy _ _ _ o)(reflexive _ _)m).
 pose(num:=natural_row G 5 _ _ (AgreementProjectedRows.small _ _ h)(digits _ _ h)0 ltac:(vm_compute;lia)).
 pose(nw:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ (include_large _ _ h)outer)(AgreementProjectedRows.small _ _ h)raw num).
 pose(arg_room:=transitive _ _ _ _ (variable_address _ _ _ _ _ _ _ _ _ h left)(transitive _ _ _ _ (include_large _ _ h)outer)).
 pose(sc:=ArithmeticScopeConstructors.leaf G true _ _ (Succ n)(nc 0)Zero raw nw (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G n))arg_room).
 pose(fr:=transitive _ _ _ _ (OpenLeaf.fresh_price G g)(Pair.grow 5 67 G g ltac:(lia))).
 pose(fresh_path:=application G _ _ _ _ _ _ (Succ n)(v 12)(w 12)fresh (Join.side_height g)(Succ b0)
    (shifted_copy _ _ _ o)app raw (shifted_room _ _ _ o)(graft_raw _ _ _ o)(graft_six _ _ _ o) sc fr mid).
 pose(widen:=Join.grow G g(Succ b0)).
 exact(OpenJoin.priced G _ _ _ _ _ _ (Succ n) _ _ _ _ (Join.middle_height g(Succ b0)) app(output _ _ _ o)(compose_room _ _ _ o)
 (ManuscriptProjectionCost.Join.enlarge _ _ _ _ _ _ _ _ widen l) fresh_path
 (ManuscriptProjectionCost.Join.enlarge _ _ _ _ _ _ _ _ widen r)).
Qed.
Print Assumptions codomain.
