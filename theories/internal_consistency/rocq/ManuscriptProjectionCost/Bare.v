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
Lemma rebase G O T V H W R L Q z n s t
 (raw:derives G(model O T(Succ O)))(dest_raw:derives G(model W R(Succ W)))(inc:derives G(Le O W))
 (src:derives G(TypingProgram.model V T(Succ O)H))(dst:derives G(TypingProgram.model L R(Succ W)Q))(le:derives G(Le V L))
 (cert:derives G(Sites.answer V H z n s t)):derives G(Sites.answer L Q z n s t).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ cert);intros J f e mv bound row;rewrite Sites.answer_ren.
 pose proof(mv _ raw)as sm;pose proof(mv _ dest_raw)as lg;rewrite model_rename in sm,lg.
 pose proof(mv _ src)as a;pose proof(mv _ dst)as b;rewrite model_ren in a,b.
 apply(Sites.put _ _ _ _ _ _ _ e bound);exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ sm lg(mv _ inc)a b(mv _ le)row).
Qed.
Lemma application G V H R W X Y n s t side z
 (src:derives G(TypingProgram.model V R(Succ W)H))(dst:derives G(TypingProgram.model X R(Succ W)Y))(raw:derives G(model W R(Succ W)))
 (le:derives G(Le V X))(orig:derives G(Le(Workspace.price(Add V side))W))
 (room:derives G(Le(receiver(capacity(Workspace.price(Add V side))V))X))
 (sc:derives G(scope R W n side))(fee:derives G(Le side z))(input:derives G(Sites.answer V H z n s t)):
 derives G(Sites.answer X Y(it 48 z)n(ap s side)(ap t side)).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ input);intros J f e mv cap edge.
 pose proof(mv _ src)as A;pose proof(mv _ dst)as B;rewrite model_ren in A,B;pose proof(mv _ raw)as C;rewrite model_rename in C.
 pose proof(mv _ orig)as D;pose proof(mv _ room)as E;cbn [rename_formula] in D,E;rewrite receiver_ren,cap_ren,price_ren in E;rewrite price_ren in D.
 pose proof(mv _ sc)as F;unfold scope in F;rewrite fact_rename in F.
 pose(P:=Graft.congruence J false _ _ _ _ _ _ _ _ _ _ _ A B C (mv _ le) D E edge F).
 rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename;unfold ap;rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply(AgreementApplicationResult.take _ _ _ _ _ _ _ _ _ P);intros I g k mg pay tree.
 rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename.
 apply(Sites.put _ _ _ _ _ _ _ k);[|exact tree].
 eapply transitive;[exact(bound _ _ _ _ pay)|exact(Prices.graft _ _ _ _ (mg _ (mv _ fee))(mg _ cap))].
Qed.
Theorem codomain G p q n a b c d A B C D L U v w z (h:supply G p)(o:opening G p q)
 (left:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)(right:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (ly:derives G(Le(v 12)z))(ry:derives G(Le(w 12)z))(fr:derives G(Le fresh z))
 (path:derives G(Sites.answer(p 11)(p 12)(it 80 z)n(lam dummy(v 10))(lam dummy(w 10)))):
 derives G(Sites.answer(q 13)(q 14)(it 163 z)(Succ n)(v 10)(w 10)).
Proof.
 pose(F:=shift_setup _ _ _ o);pose(raw:=opening_raw _ _ _ o);pose(app:=AgreementOpeningFrame.application _ _ _ o).
 pose(outer:=transitive _ _ _ _ (ShiftFrame.old_final _ _ F)(raw_room _ _ _ o)).
 pose(leaf:=fun x y (r:derives G(Sites.answer(p 9)(p 10)(it 32 z)(Succ n)x y))=>
 rebase _ _ _ _ _ _ _ _ _ _ _ _ _ (large _ _ h)raw outer(compared _ _ h)app(beta_room _ _ _ o)r).
 pose(l:=leaf _ _(OpenBody.endpoint _ _ _ _ _ _ _ _ _ _ h left ly fr));pose(r:=leaf _ _(OpenBody.endpoint _ _ _ _ _ _ _ _ _ _ h right ry fr)).
 pose(m:=ShiftBody.shifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h o left right path).
 pose(mid:=rebase _ _ _ _ _ _ _ _ _ _ _ _ _ (ShiftFrame.target_raw _ _ F)raw(raw_room _ _ _ o)(ShiftFrame.target_six _ _ F)(shifted_copy _ _ _ o)(reflexive _ _)m).
 pose(num:=natural_row G 5 _ _ (AgreementProjectedRows.small _ _ h)(digits _ _ h)0 ltac:(vm_compute;lia)).
 pose(nw:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ (include_large _ _ h)outer)(AgreementProjectedRows.small _ _ h)raw num).
 pose(arg_room:=transitive _ _ _ _ (variable_address _ _ _ _ _ _ _ _ _ h left)(transitive _ _ _ _ (include_large _ _ h)outer)).
 pose(sc:=ArithmeticScopeConstructors.leaf G true _ _ (Succ n)(nc 0)Zero raw nw (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G n))arg_room).
 pose(apply_fresh:=application G _ _ _ _ _ _ (Succ n)(v 12)(w 12)fresh(it 83 z) (shifted_copy _ _ _ o)app raw (shifted_room _ _ _ o)(graft_raw _ _ _ o)(graft_six _ _ _ o) sc
 (transitive _ _ _ _ fr(ArithmeticTermTowerBounds.increasing 83 G z))mid).
 exact(Join.priced G _ _ _ _ _ _ (Succ n) _ _ _ _ (it 131 z) app(output _ _ _ o)(compose_room _ _ _ o)
 (Join.enlarge _ _ _ _ _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 32 131 ltac:(lia) G z)l)
 apply_fresh (Join.enlarge _ _ _ _ _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 32 131 ltac:(lia) G z)r)).
Qed.
Print Assumptions codomain.
