(** Compare the two instantiations with one operand lift under the common
    family. Its signed key is oriented from the new result to the old one. *)
From ManuscriptPricedJoin Require Family Common Assembly Result Join.
From ManuscriptPricedInputs Require Align.
From ManuscriptHitFamilies Require Bank Cuts Edges.
From ManuscriptUntaggedEquality Require Sites StageModels StagePrices.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites AnswerViews.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
From ManuscriptOuterFamily Require Price.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem erased G z V H P0 P K n u B T w b v Y o x y eu h
 (vw:le G V z)(hz:le G(Family.price h)z)(raw0:derives G(raw V P0))(joint:derives G(six V H V P0))
 (bank:Bank.tables G z P K)(left:derives G(Cuts.side V H V P0 n u B T w b))(right:derives G(Cuts.side V H V P0 n v B Y o b))
 (forward:derives G(SignedRows.row V H n eu o w))
 (lc:derives G(sub(Bank.raw_width z)P Zero w b x))(rc:derives G(sub(Bank.raw_width z)P Zero o b y))
 (bb:le G b(Q h))(bw:le G w(Q h))(bo:le G o(Q h))(be:le G(unary ESym eu)(Q h)):
 derives G(Sites.answer(Bank.width z)(K 3)(Common.price h)n x y).
Proof.
 pose(U:=Bank.raw_width z);pose(S:=it 512 z);pose(M:=it 3584 z);pose(X:=Bank.width z).
 pose(orig:=StageModels.raw_model _ _ _ _ _ _ bank);pose(members:=StageModels.members _ _ _ _ _ _ bank).
 pose(src:=snd(members 0 ltac:(lia)));pose(dst:=snd(members 3 ltac:(lia))).
 pose(rank:=fun i j (ok:i<=j)=>ArithmeticTermTowerBounds.height_monotone i j ok G z).
 pose(incl:=fun i=>ArithmeticTermTowerBounds.increasing i G z).
 pose(raw_in:=transitive _ _ _ _ vw(incl 2560));pose(six_in:=transitive _ _ _ _ vw(incl 512)).
 pose(copied:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ raw0 orig raw_in joint src six_in forward).
 pose(rev:=Align.reverse G V H S(K 0)U P n eu o w z src(rank 256 512 ltac:(lia))vw forward copied).
 pose(co:=and_left _ _ _ left);pose(cb:=and_left _ _ _(and_right _ _ _ left));pose(ov:=and_left _ _ _ right).
 pose(fn:=Edges.abstraction G z V H V P0 U P vw vw raw0 joint orig(rank 512 2560 ltac:(lia)) _ _ _ _ _ co cb).
 pose(sc:=Edges.scoped G z V H V P0 U P vw vw raw0 joint orig(rank 512 2560 ltac:(lia))).
 pose(lam:=TypingProgram.lam TypingProgram.dummy b).
 assert(lfit:le G lam S).
 {
   eapply transitive;[exact(Family.abstraction G h b bb)|].
   eapply transitive;[|exact(transitive _ _ _ _ hz(incl 512))]. apply Double.mono.
   eapply transitive;[|apply Physical.steps_grow with(n:=21)].
   eapply transitive;[|apply Physical.steps_grow with(n:=24)]. apply ArithmeticAdditionCancellation.extend_right. }
 assert(lifted:le G(Q(Family.first h))(Add U M)).
 { eapply transitive;[|exact(transitive _ _ _ _ hz(transitive _ _ _ _ (incl 2560)(ArithmeticAdditionCancellation.extend_right G U M)))].
   apply Double.mono. eapply transitive;[apply Family.grow|apply Physical.steps_grow]. }
 exact(Common.erased G S(K 0)U P X(K 3)n b w o x y(unary ESym eu)h(Add U M) src dst orig(rank 512 4226 ltac:(lia))
 (Assembly.base G S lam U lfit(StagePrices.paid G false StagePrices.variable 512 2560 z ltac:(vm_compute;lia)))
 (Assembly.room G S lam X lfit(StagePrices.paid G true StagePrices.variable 512 4226 z ltac:(vm_compute;lia)))
 (Bank.beta_fee G z)(ArithmeticAdditionCancellation.extend_right G U M)lifted fn(sc _ _ _ co)(sc _ _ _ ov)lc rc rev bb bw bo be).
Qed.

Theorem packet G z V H P0 P K n u B T w b v Y o eu h
 (vw:le G V z)(hz:le G(Family.price h)z)(raw0:derives G(raw V P0))(joint:derives G(six V H V P0))
 (bank:Bank.tables G z P K)(left:derives G(Cuts.side V H V P0 n u B T w b))(right:derives G(Cuts.side V H V P0 n v B Y o b))
 (forward:derives G(SignedRows.row V H n eu o w))(bb:le G b(Q h))(bw:le G w(Q h))(bo:le G o(Q h))(be:le G(unary ESym eu)(Q h)):
 derives G(ManuscriptPricedJoin.Result.packet(Bank.width z)(K 3)(Common.price h)n T Y).
Proof.
 pose(src:=StageModels.raw_model _ _ _ _ _ _ bank);pose(dst:=snd(StageModels.members _ _ _ _ _ _ bank 3 ltac:(lia))).
 pose(cut:=Cuts.into G z V H V P0 (Bank.raw_width z)P(Bank.width z)(K 3)).
 assert(cr:le G(it Prices.raw z)(Bank.raw_width z))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.raw;lia).
 assert(cs:le G(it Prices.six z)(Bank.width z))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.six;lia).
 eapply(Cuts.read_pair G (Bank.raw_width z)P(Bank.width z)(K 3)n w b T o b Y _
  (cut _ _ _ _ _ _ vw vw raw0 joint src dst cr cs left)
  (cut _ _ _ _ _ _ vw vw raw0 joint src dst cr cs right)).
 intros J f m x y lc rc cx cy;rewrite ManuscriptPricedJoin.Result.packet_ren.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Cuts.side_ren in l,r.
 pose proof(m _ raw0)as old;rewrite model_rename in old;pose proof(m _ joint)as six0;rewrite model_ren in six0.
 pose proof(m _ forward)as edge;unfold SignedRows.row in edge;rewrite fact_rename in edge.
 unfold Bank.raw_width in lc,rc;rewrite ArithmeticTermTowerBounds.iterate_rename in lc,rc.
 unfold Bank.width in cx,cy|-*;rewrite ArithmeticTermTowerBounds.iterate_rename in cx,cy|-*.
 eapply ManuscriptPricedJoin.Result.put;[exact cx|exact cy|].
 exact(erased J (rn f z)(rn f V)(rn f H)(rn f P0)(rn f P)(RoundLogic.mapped(rn f)K)
  (rn f n)(rn f u)(rn f B)(rn f T)(rn f w)(rn f b)(rn f v)(rn f Y)(rn f o)x y(rn f eu)(rn f h)(m _ vw)(m _ hz)old six0(ManuscriptHitFamilies.Bank.move G J f z P K m bank)
  l r edge lc rc(m _ bb)(m _ bw)(m _ bo)(m _ be)).
Qed.
Print Assumptions packet.
