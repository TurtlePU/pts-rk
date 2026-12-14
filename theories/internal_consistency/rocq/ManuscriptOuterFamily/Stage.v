(** Assemble both cut sides from the one selected product codomain and
    the old-to-new operand edge. The new family value is chosen here. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticModelCarrier.
From ManuscriptPricedReturn Require Payment.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Cuts.
From ManuscriptPricedInputs Require Receive.
From ManuscriptErasureLifting Require Donor.
From AgreementIntegration Require AgreementProductView AgreementRebase.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews GradeInduction TypingViews.
From ManuscriptOuterFamily Require Prepare Destination Output.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition width V W pool:=Destination.width(Prepare.stage V W)pool.
Lemma width_ren V W pool f:rn f(width V W pool)=width(rn f V)(rn f W)(rn f pool).
Proof. unfold width;rewrite Destination.width_ren,Prepare.stage_ren;reflexivity. Qed.
Lemma edge_ren V H n u U o w e f:rename_formula f(Edge.rows V H n u U o w e)=
 Edge.rows(rn f V)(rn f H)(rn f n)(rn f u)(rn f U)(rn f o)(rn f w)(rn f e).
Proof. unfold Edge.rows,Edge.code,Edge.tree;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem write G W R V H P0 K0 U P X K n u B v Y o w eu pool
 (old:derives G(raw W R))(src:derives G(six V H W R))(mid:derives G(raw(Prepare.stage V W)P0))
 (sm:derives G(six(Prepare.stage V W)K0(Prepare.stage V W)P0))(dst:derives G(raw U P))(recv:derives G(six X K U P))
 (wr:le G(width V W pool)U)(sr:le G(width V W pool)X)
 (found:derives G(Prepare.prepared(Prepare.stage V W)P0 K0 n u B))
 (old_cut:derives G(Receive.cut W R v B Y))(edge:derives G(Edge.rows V H n v u o w eu))
 (up:le G u(Q(Payment.inputs pool)))(bp:le G B(Q(Payment.inputs pool)))(vp:le G v(Q(Payment.inputs pool)))
 (ep:le G eu(Q pool))(pos:le G(Succ Zero)pool):
 derives G(Output.packet U P X K n u B Y(Q(Payment.written pool))).
Proof.
 pose(S:=Prepare.stage V W). pose(inc:=Prepare.inclusion G V W).
 pose(vv:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G V W)inc).
 pose(ww:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G V W)inc).
 pose(copy:=fun k xs=>AgreementRebase.store G W R V H S P0 S K0 k xs old mid ww src sm vv).
 pose(cc:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ ww old mid old_cut).
 pose(o0:=copy _ _ (and_left _ _ _ edge));pose(w0:=copy _ _(and_left _ _ _(and_right _ _ _ edge))).
 pose(d0:=copy _ _(and_right _ _ _(and_right _ _ _ edge))).
 eapply(Prepare.read _ _ _ _ _ _ _ _ found);intros J f m T b fam cut;rewrite Output.packet_ren.
 pose proof(m _ cc)as oldcut;pose proof(m _ o0)as co;pose proof(m _ w0)as cw;pose proof(m _ d0)as signed.
 rewrite fact_rename in oldcut,co,cw,signed.
 pose proof(m _ mid)as orig;pose proof(m _ sm)as six0;rewrite model_rename in orig;rewrite model_ren in six0.
 pose proof(m _ dst)as dest;pose proof(m _ recv)as six1;rewrite model_rename in dest;rewrite model_ren in six1.
 pose proof(m _ wr)as ur;pose proof(m _ sr)as xr;cbn [rename_formula]in ur,xr;unfold width in ur,xr;rewrite Destination.width_ren in ur,xr.
 eapply(Destination.from_sides J(rn f S)(rn f K0)(rn f P0)(rn f U)(rn f P)(rn f X)(rn f K)(rn f n)(rn f u)(rn f B)T
 (rn f w)b(rn f v)(rn f Y)(rn f o)(rn f eu)(rn f pool)orig six0 dest six1 ur xr).
 - exact(and_intro _ _ _ cw(and_intro _ _ _ fam cut)).
 - exact(and_intro _ _ _ co(and_intro _ _ _ fam oldcut)).
 - exact signed.
 - exact(m _ up).
 - exact(m _ bp).
 - exact(m _ vp).
 - exact(m _ ep).
 - exact(m _ pos).
Qed.
Theorem at_receiver G W R V H U P X K n C E key F ca cb A B g oldU u Y o w eu pool
 (old:derives G(raw W R))(src:derives G(six V H W R))(dst:derives G(raw U P))(recv:derives G(six X K U P))
 (wr:le G(width V W pool)U)(sr:le G(width V W pool)X)
 (op:derives G(typed V H n C E key F(TypingProgram.prod ca cb A B)g))
 (old_cut:derives G(Receive.cut W R oldU B Y))(edge:derives G(Edge.rows V H n oldU u o w eu))
 (up:le G u(Q(Payment.inputs pool)))(bp:le G B(Q(Payment.inputs pool)))(vp:le G oldU(Q(Payment.inputs pool)))
 (ep:le G eu(Q pool))(pos:le G(Succ Zero)pool):
 derives G(Output.packet U P X K n u B Y(Q(Payment.written pool))).
Proof.
 eapply(Donor.aux G(Prepare.stage V W));intros J f m P0 K0 mid sm;rewrite Output.packet_ren.
 pose proof(m _ old)as raw0;pose proof(m _ src)as six0;rewrite model_rename in raw0;rewrite model_ren in six0.
 pose proof(m _ dst)as raw1;pose proof(m _ recv)as six1;rewrite model_rename in raw1;rewrite model_ren in six1.
 pose proof(m _ op)as typed0;unfold typed in typed0;rewrite fact_rename in typed0;cbn [map]in typed0;rewrite AgreementProductView.product_ren in typed0.
 pose proof(m _ old_cut)as cut;unfold Receive.cut in cut;rewrite fact_rename in cut.
 pose proof(m _ edge)as path;rewrite edge_ren in path.
 rewrite !Prepare.stage_ren in mid,sm.
 pose(found:=Prepare.from_operator J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw0 six0 mid sm typed0 cut path).
 pose proof(m _ wr)as ur;pose proof(m _ sr)as xr;cbn [rename_formula]in ur,xr;rewrite width_ren in ur,xr.
 exact(write J _ _ _ _ P0 K0 _ _ _ _ _ _ _ _ _ _ _ _ (rn f pool)raw0 six0 mid sm raw1 six1 ur xr found cut path
 (m _ up)(m _ bp)(m _ vp)(m _ ep)(m _ pos)).
Qed.
Print Assumptions at_receiver.
