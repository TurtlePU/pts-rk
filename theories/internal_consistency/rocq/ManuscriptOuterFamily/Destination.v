(** Price both full substitutions from their literal inputs and install all
    three six rows in a prescribed receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticModelCarrier.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedJoin Require Family Common.
From ManuscriptPricedReturn Require Payment.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedErasure Require Erasure.
From ManuscriptHitFamilies Require Cuts Bank.
From ManuscriptPricedInputs Require Receive.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptUntaggedEquality Require StageAllocation StageModels.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptOuterFamily Require Price Output Comparison.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition seed V pool:=Add V(Family.price(Payment.erased pool)).
Definition width V pool:=Bank.width(seed V pool).
Lemma seed_ren V pool f:rn f(seed V pool)=seed(rn f V)(rn f pool).
Proof. reflexivity. Qed.
Lemma width_ren V pool f:rn f(width V pool)=width(rn f V)(rn f pool).
Proof. unfold width,Bank.width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem from_sides G V H R U P X K n u B T w b v Y o eu pool
 (old:derives G(raw V R))(joint:derives G(six V H V R))(dst:derives G(raw U P))(recv:derives G(six X K U P))
 (wr:le G(width V pool)U)(sr:le G(width V pool)X)
 (left:derives G(Cuts.side V H V R n u B T w b))(right:derives G(Cuts.side V H V R n v B Y o b))
 (forward:derives G(SignedRows.row V H n eu o w))
 (up:le G u(Q(Payment.inputs pool)))(bp:le G B(Q(Payment.inputs pool)))(vp:le G v(Q(Payment.inputs pool)))
 (ep:le G eu(Q pool))(pos:le G(Succ Zero)pool):
 derives G(Output.packet U P X K n u B Y(Q(Payment.written pool))).
Proof.
 pose(z:=seed V pool);pose(h:=Payment.erased pool).
 pose(vz:=ArithmeticAdditionCancellation.extend_right G V(Family.price h));pose(hz:=ArithmeticDigitBounds.extend_left G V(Family.price h)).
 pose(op:=and_left _ _ _ left);pose(body:=and_left _ _ _(and_right _ _ _ left));pose(orig:=and_left _ _ _ right).
 pose(cut0:=and_right _ _ _(and_right _ _ _ left));pose(cut1:=and_right _ _ _(and_right _ _ _ right)).
 pose(cfee:=Double.mono _ _ _(Payment.code _ _ pos));pose(rfee:=Double.mono _ _ _(Payment.cut G pool)).
 pose(wp:=transitive _ _ _ _ (Erasure.bound _ _ _ _ _ _ _ _ _ old joint op up)cfee).
 pose(bc:=transitive _ _ _ _ (Erasure.bound _ _ _ _ _ _ _ _ _ old joint body bp)cfee).
 pose(oc:=transitive _ _ _ _ (Erasure.bound _ _ _ _ _ _ _ _ _ old joint orig vp)cfee).
 pose(tp:=transitive _ _ _ _ (Cut.accepted _ _ _ _ _ _ _ _ _ old cut0 up bp)rfee).
 pose(yp:=transitive _ _ _ _ (Cut.accepted _ _ _ _ _ _ _ _ _ old cut1 vp bp)rfee).
 pose(rev:=Price.reverse G pool eu pos ep).
 pose(price:=transitive _ _ _ _ (Price.common G h)(Double.mono _ _ _(Payment.family _ _ pos))).
 eapply(StageAllocation.open_at G z 2560 4 Bank.levels);intros J f m P0 K0 bank;rewrite Output.packet_ren.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Cuts.side_ren in l,r.
 pose proof(m _ old)as raw0;pose proof(m _ joint)as six0;rewrite model_rename in raw0;rewrite model_ren in six0.
 pose proof(m _ dst)as raw1;pose proof(m _ recv)as six1;rewrite model_rename in raw1;rewrite model_ren in six1.
 pose proof(m _ forward)as eq;unfold SignedRows.row in eq;rewrite fact_rename in eq.
 pose(found:=Comparison.packet J(rn f z)(rn f V)(rn f H)(rn f R)P0 K0 (rn f n)(rn f u)(rn f B)(rn f T)
  (rn f w)(rn f b)(rn f v)(rn f Y)(rn f o)(rn f eu)(rn f h)(m _ vz)(m _ hz)raw0 six0 bank l r eq(m _ bc)(m _ wp)(m _ oc)(m _ rev)).
 pose(rm:=StageModels.raw_model _ _ _ _ _ _ bank);pose(sm:=snd(StageModels.members _ _ _ _ _ _ bank 3 ltac:(lia))).
 pose(newcut:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ (m _ vz)
  (ArithmeticTermTowerBounds.increasing 2560 J(rn f z)))raw0 rm(and_right _ _ _(and_right _ _ _ l))).
 pose proof(m _ wr)as ur;pose proof(m _ sr)as xr;cbn [rename_formula]in ur,xr;rewrite width_ren in ur,xr.
 eapply Output.copy;[exact rm|exact sm|exact raw1|exact six1|
  eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 2560 4226 ltac:(lia))|exact ur]|exact xr|
  exact newcut|exact(m _ tp)|exact(m _ yp)|exact(m _ price)|exact found].
Qed.
Print Assumptions from_sides.
