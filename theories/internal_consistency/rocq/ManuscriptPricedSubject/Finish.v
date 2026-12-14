(** Append the erased beta step to the selected application path. *)
From ManuscriptPricedSubject Require Prefix.
From ManuscriptPricedLift Require Endpoint Profile Application.
From ManuscriptPricedJoin Require Join Key.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation Q:=Double.ceiling. Local Abbreviation le G s t:=(derives G(Le s t)).
Local Abbreviation red:=(SignedRows.redex TypingProgram.dummy).
Local Abbreviation sc W R n t:=(fact R(Succ W)Scope[n;t]).
Lemma raise G d h t (small:le G t(Q d)):le G t(Q(Prefix.height d h)).
Proof. eapply transitive;[exact small|apply Double.mono].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply(Physical.steps_grow 38 G(Profile.base d h))]. Qed.
Lemma red_ren b u f:rn f(red b u)=red(rn f b)(rn f u).
Proof. unfold SignedRows.redex;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem append G A L X K W R n s b u t d h
 (old:derives G(TypingProgram.model A R(Succ W)L))(dst:derives G(TypingProgram.model X R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(grow:le G A X)(room:le G(BetaJoin.limit(Add W A))X)
 (ann:derives G(sc W R n TypingProgram.dummy))(body:derives G(sc W R(Succ n)b))(arg:derives G(sc W R n u))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;t]))(b0:le G b(Q d))(u0:le G u(Q d))
 (path:derives G(Endpoint.answer A L n(Q(Prefix.height d h))s(red b u))):
 derives G(Endpoint.answer X K n(Prefix.output d h)s t).
Proof.
 eapply Endpoint.open_answer;[exact path|];intros J f mv p small signed.
 rewrite Endpoint.answer_ren;rewrite red_ren in signed.
 pose proof(mv _ old)as o;pose proof(mv _ dst)as m;rewrite TypingViews.model_ren in o,m.
 pose proof(mv _ raw)as r;rewrite model_rename in r.
 pose proof(mv _ room)as fee;cbn [rename_formula]in fee;unfold BetaJoin.limit in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(mv _ ann)as aa;pose proof(mv _ body)as bb;pose proof(mv _ arg)as uu;pose proof(mv _ cut)as cut';rewrite fact_rename in aa,bb,uu,cut'.
 pose(bill:=ArithmeticDigitBounds.extend_left J(rn f W)(rn f A)).
 pose(paid:=fun i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i signed)bill).
 pose(row:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ r r(reflexive _ _)o m(mv _ grow)signed).
 pose(w:=Join.finish J(rn f X)(rn f K)(rn f W)(rn f R)(rn f n)(rn f s)(rn f b)(rn f u)(rn f t)p
  (Add(rn f W)(rn f A))(Prefix.height(rn f d)(rn f h))m fee(ArithmeticAdditionCancellation.extend_right _ _ _)(paid 1)(paid 2)
  aa bb uu cut' row (raise _ _ _ _ (mv _ b0))(raise _ _ _ _ (mv _ u0))small).
 exact(Endpoint.put _ _ _ _ _ _ _ _ (and_left _ _ _ w)(and_right _ _ _ w)).
Qed.
Print Assumptions append.
