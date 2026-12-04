(** A full-tag beta cut produces the actual C-equation packet in the
    prescribed models, with the single literal EReduce key. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBeta Require Square Paid.
From ManuscriptFinalConv Require Evidence.
From ManuscriptSourceSix Require SignedBeta SignedRows WrittenEndpoints.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptErasureScope Require Scope.
From ManuscriptUntaggedEquality Require SourceRoom.
From AgreementIntegration Require AgreementRebase.
From ManuscriptSignedShift Require Allocated.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticCallArguments ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation rn:=rename_term.
Theorem in_scope_bank G F O W R V H U P X K b z S n A t u y l s w r
 (observer:derives G(raw F O))(old:derives G(raw W R))(joint:derives G(six V H W R))
 (dest:derives G(raw U P))(recv:derives G(six X K U P))(scopes:derives G(raw(Paid.scope_bank b)S))
 (wb:le G W b)(vb:le G V b)(fee:le G(Paid.limit b)z)(uw:le G z U)(xw:le G z X)
 (full:derives G(row F O Substitute[Zero;u;t;y]))
 (lhs:derives G(row V H Code[n;red A t u;l]))(body:derives G(row V H Code[Succ n;t;s]))
 (arg:derives G(row V H Code[n;u;w]))(rhs:derives G(row V H Code[n;y;r])):
 derives G(Evidence.packet X K z n(red A t u)y).
Proof.
 pose(lo:=ArithmeticTermTowerBounds.increasing 256 G b).
 pose(bu:=transitive _ _ _ _ fee uw). pose(bx:=transitive _ _ _ _ fee xw).
 pose(incl:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G b)bu).
 pose(src:=transitive _ _ _ _ wb lo).
 pose(grow:=ArithmeticTermTowerBounds.monotone 256 _ _ _ vb).
 pose(digits:=transitive _ _ _ _ (SourceRoom.scope_digits G b)(ArithmeticTermTowerBounds.height_monotone 21 256 ltac:(lia) G b)).
 pose(sc:=fun n0 tmp a=>ManuscriptErasureScope.Scope.scope G V H W R(Paid.scope_bank b)S joint old scopes src grow digits n0 tmp a).
 pose(sb:=sc _ _ _ body). pose(su:=sc _ _ _ arg).
 pose(cut:=Square.erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ observer old joint scopes dest
   (transitive _ _ _ _ (Paid.target _ b)bu)full arg body rhs su sb).
 pose(num:=Payment.within _ _ _ _ _ 0 arg).
 pose(fits:=fun term0 (p:le G term0 V)=>transitive _ _ _ _ p vb).
 pose(budget:=Paid.beta G b n s w r (fits _ num)(fits _ (Payment.within _ _ _ _ _ 2 body))
   (fits _ (Payment.within _ _ _ _ _ 2 arg))(fits _ (Payment.within _ _ _ _ _ 2 rhs))).
 pose(ds:=WrittenEndpoints.dummy_scope G U P V n dest num(transitive _ _ _ _ (Paid.annotation _ _ _ vb)bu)
   (transitive _ _ _ _ digits incl)).
 pose(move:=fun xs=>ArithmeticModelCarrier.original_fact G(Paid.scope_bank b)U S P Scope xs incl scopes dest).
 pose(tick:=SignedRows.beta G X P(Succ U)K n dummy s w r recv ds(move _ sb)(move _ su)cut
  (transitive _ _ _ _ budget bx)).
 pose(eq:=SignedBeta.redex G V H W R n A t u s w l joint old lhs body arg).
 pose(copy:=fun xs=>AgreementRebase.store G W R V H U P X K Code xs old dest(transitive _ _ _ _ src incl)joint recv
   (transitive _ _ _ _ vb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G b)bx))).
 eapply(Evidence.put G X K z n(red A t u)y l r(Paid.key s w)(copy _ lhs)(copy _ rhs)).
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact eq|apply eq_reflexivity|exact tick].
 - eapply transitive;[apply(Paid.written G w s b);apply fits;first[exact(Payment.within _ _ _ _ _ 2 body)|exact(Payment.within _ _ _ _ _ 2 arg)]|exact fee].
Qed.
Theorem from_full G F O W R V H U P X K b z n A t u y l s w r
 (observer:derives G(raw F O))(old:derives G(raw W R))(joint:derives G(six V H W R))
 (dest:derives G(raw U P))(recv:derives G(six X K U P))
 (wb:le G W b)(vb:le G V b)(fee:le G(Paid.limit b)z)(uw:le G z U)(xw:le G z X)
 (full:derives G(row F O Substitute[Zero;u;t;y]))
 (lhs:derives G(row V H Code[n;red A t u;l]))(body:derives G(row V H Code[Succ n;t;s]))
 (arg:derives G(row V H Code[n;u;w]))(rhs:derives G(row V H Code[n;y;r])):
 derives G(Evidence.packet X K z n(red A t u)y).
Proof.
 eapply(ManuscriptSignedShift.Allocated.raw_table G(Paid.scope_bank b));intros J f m S _ scopes.
 rewrite Evidence.moved. unfold red;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ observer)as src;pose proof(m _ old)as bank;pose proof(m _ dest)as out;rewrite model_rename in src,bank,out.
 pose proof(m _ joint)as six0;pose proof(m _ recv)as six1;rewrite TypingViews.model_ren in six0,six1.
 pose proof(m _ full)as c;pose proof(m _ lhs)as L;pose proof(m _ body)as B;pose proof(m _ arg)as A0;pose proof(m _ rhs)as Y.
 rewrite fact_rename in c,L,B,A0,Y. cbn[map]in L;unfold red in L;rewrite !ArithmeticBinaryConstructors.binary_rename in L.
 pose proof(m _ fee)as paid;cbn[rename_formula]in paid;unfold Paid.limit in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 unfold Paid.scope_bank in scopes;rewrite ArithmeticTermTowerBounds.iterate_rename in scopes.
 exact(in_scope_bank J _ _ _ _ _ _ _ _ _ _ (rn f b)(rn f z) S _ _ _ _ _ _ _ _ _ src bank six0 out six1 scopes
   (m _ wb)(m _ vb)paid(m _ uw)(m _ xw)c L B A0 Y).
Qed.
Print Assumptions from_full.
