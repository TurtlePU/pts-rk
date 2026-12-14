(** Assemble both paired judgements at the prescribed receiver. The
    temporary spine checker is allocated before the whole-product walk. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptHitGeneration Require Principal Tables.
From ManuscriptFiringDomain Require Funding.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptErasureLifting Require Donor.
From ManuscriptPricedSpine Require Whole.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedGeneration Require Compare State Result.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma at_stage G e a h U P K M O H (input:State.request G e a h)
 (dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U)
 (raw:derives G(model(State.stage e)O(Succ(State.stage e))))
 (six:derives G(TypingProgram.model(State.stage e)O(Succ(State.stage e))H)):
 derives G(Result.result e a U K M h(State.bill h)).
Proof.
 pose(z:=Add(Tables.seed e)(e 15)).
 pose(top:=ArithmeticAdditionCancellation.extend_right G(Tables.seed e)(e 15)).
 pose(vc:=transitive _ _ _ _ (fst(fst(Tables.prices G e)))top).
 pose(wc:=transitive _ _ _ _ (snd(fst(Tables.prices G e)))top).
 pose(tab:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(Tables.seed e)(e 15))
 (ArithmeticTermTowerBounds.increasing 1026 G z)).
 eapply(Whole.from_pair G e(a 10)(a 4)(a 5)(a 6)(a 7)(Q h)z(State.stage e)O H _
  (State.models input)raw six vc wc(reflexive _ _)tab(State.operator input)(State.opfit input)(State.caller input)).
 intros J f m B i j k stored left path;rewrite Result.result_ren,State.bill_ren.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 pose proof(m _ raw)as ro;rewrite model_rename in ro.
 pose proof(m _ six)as si;rewrite model_ren in si.
 exact(Compare.products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (State.move _ _ _ _ _ _ m input)
 (Models.move _ _ _ _ _ _ _ _ _ m dst)cap ro si stored left path).
Qed.

Lemma in_receiver G e a h U P K M (input:State.request G e a h)
 (dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U):
 derives G(Result.result e a U K M h(State.bill h)).
Proof.
 eapply(Donor.aux G(State.stage e));intros J f m O H raw six.
 rewrite Result.result_ren,State.bill_ren.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 rewrite State.stage_ren in raw,six.
 exact(at_stage _ _ _ _ _ _ _ _ _ _ (State.move _ _ _ _ _ _ m input)
 (Models.move _ _ _ _ _ _ _ _ _ m dst)cap raw six).
Qed.

Theorem from_models G e a h U P K M
 (raw:derives G(model(e 2)(e 3)(Succ(e 2))))(models:derives G(Body.models e))
 (op:derives G(Principal.operator e a))(arg:derives G(Principal.operand e a))
 (dn:derives G(fact(e 3)(Succ(e 2))Natural[a 4;a 8]))(cn:derives G(fact(e 3)(Succ(e 2))Natural[a 5;a 9]))
 (opfit:le G(a 10)(Q h))(argfit:le G(a 11)(Q h))(caller:le G(State.full a)(Q h))
 (dst:Receiver.worlds G U P K M)(fee:le G(State.width e h)U):
 derives G(Result.result e a U K M h(State.bill h)).
Proof.
 eapply(Funding.prepare G e _ raw models);intros J f T m resources.
 rewrite Result.result_ren,State.bill_ren.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 pose proof(m _ op)as o;rewrite Principal.operator_ren in o.
 pose proof(m _ arg)as v;unfold Principal.operand in v;rewrite TypedCap.paired_ren in v.
 pose proof(m _ dn)as an;pose proof(m _ cn)as bn;rewrite fact_rename in an,bn.
 pose proof(m _ caller)as c;cbn [rename_formula]in c;unfold State.full in c;rewrite Body.prod_ren in c.
 exact(in_receiver J(Funding.spine(act f e)T)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f M)
 (State.Build_request _ _ _ _ resources o v an bn(m _ opfit)(m _ argfit)c)
 (Models.move _ _ _ _ _ _ _ _ _ m dst)cap).
Qed.
Print Assumptions from_models.
