(** Install a selected principal substitution at its original caller. The
    principal classifier may differ from the substituted caller family. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require Settings.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptHitDelivery Require Install.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedPrincipal Require Bill Witness Return.
From ManuscriptPricedGeneration Require Domain.
From ManuscriptPricedReturn Require Heights AtApplication.
From ManuscriptPricedFire Require Frame Exposure Selected Bills.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Ltac part h i :=
 lazymatch i with O=>exact(and_left _ _ _ h)
 | S ?k=>let tail:=constr:(and_right _ _ _ h) in part tail k end.
Theorem install G e a t d W P H K v U R X L T c
 (s:ManuscriptPricedFire.Frame.input G e a t)(world:Receiver.worlds G W P H K)
 (known:derives G(Selected.packet e a t d W H K v))(dst:Receiver.worlds G U R X L)
 (cut:derives G(Computation.cut U R(t 4)(v 0)T))
 (body:derives G(CertificateLabels.paired U L U X(a 0)(a 1)(a 2)c(t 6)(t 7)T(v 2)))
 (amount:le G c(Q(Bill.height(AtApplication.pool e a)))):derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 pose(z:=AtApplication.pool e a);pose(unit:=Heights.unit G(e 20)(a 9)(a 10)).
 pose(M:=ManuscriptPricedFire.Frame.models s).
 pose(price:=ManuscriptPricedFire.Frame.prices _ _ _ _ s).
 pose(xs:=Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)).
 assert(fam:Witness.edge G W P W H (Succ(a 0))(v 0)(a 6)(v 7)(v 8)(v 9)).
 { constructor;[exact(Models.raw world)|exact(Models.six world)|].
   apply and_intro;[part known 14|apply and_intro;[part known 15|part known 16]]. }
 assert(op:Witness.edge G(e 2)(e 3)(e 6)(e 7)(a 0)(a 8)(t 4)(t 13)(t 14)(t 15)).
 { constructor;[exact(Settings.raw _ _ M)|exact(Settings.dest_typing _ _ M)|exact(ManuscriptPricedFire.Frame.path s)]. }
 assert(old:le G(Q z)(Q(Bill.height z))) by (apply Double.mono;eapply Bills.widen;[|apply Heights.start];lia).
 assert(grade:derives G(Eq(a 12)(v 2))) by (part known 5).
 eapply(ManuscriptPricedPrincipal.Return.install G e a(t 0)(t 1)(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)(t 8)(t 9)(t 10)
 U R U X U L c T(v 0) W P W H(e 2)(e 3)(e 6)(e 7)(v 7)(v 8)(v 9)(t 13)(t 14)(t 15)
 M(ManuscriptPricedFire.Frame.funding s)(ManuscriptPricedFire.Frame.fired s)dst
 (ManuscriptHitDelivery.Install.regrade _ _ _ _ _ _ _ _ _ _ _ _ _ _ grade body)cut fam op).
 - exact(transitive _ _ _ _ (Endpoint.member _ _ xs 19 _ eq_refl price)old).
 - eapply transitive;[part known 17|exact old].
 - eapply transitive;[part known 10|apply Double.mono;eapply Bills.widen;[|apply Bills.compared,unit];lia].
 - exact(transitive _ _ _ _ (Endpoint.member _ _ xs 23 _ eq_refl price)old).
 - eapply transitive;[exact amount|apply Double.mono;eapply transitive;apply Double.operand].
Qed.
Print Assumptions install.
