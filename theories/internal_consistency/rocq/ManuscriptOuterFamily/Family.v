(** Price a retained dependent application at the caller's original
    classifier. The callback receives the actual output cut and a signed
    comparison from its erasure to the erasure of the caller's classifier. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticEquality.
From ManuscriptPricedReturn Require Payment.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedInputs Require Receive.
From ManuscriptHitCommon Require Edge.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptErasureLifting Require Donor.
From AgreementIntegration Require AgreementProductView.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews GradeInduction TypingViews.
From ManuscriptOuterFamily Require Output Stage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).

Definition at_receiver:=Stage.at_receiver.
Definition use G n u B Y pool Z:=forall J f,moves G J f->forall U P X K T l r ep,
 derives J(raw U P)->derives J(six X K U P)->derives J(Receive.cut U P(rn f u)(rn f B)T)->
 derives J(erases X K(rn f n)T l)->derives J(erases X K(rn f n)(rn f Y)r)->
 derives J(SignedRows.row X K(rn f n)ep l r)->le J T(Q(Payment.written(rn f pool)))->
 le J(rn f Y)(Q(Payment.written(rn f pool)))->le J ep(Q(Payment.written(rn f pool)))->
 derives J(rename_formula f Z).

Theorem from_operator G W R V H n C E key F ca cb A B g oldU U oldY o w eu pool Z
 (M:derives G(raw W R))(S:derives G(six V H W R))(op:derives G(typed V H n C E key F(TypingProgram.prod ca cb A B)g))
 (old_cut:derives G(Receive.cut W R oldU B oldY))(edge:derives G(Edge.rows V H n oldU U o w eu))
 (u_price:le G U(Q(Payment.inputs pool)))(body_price:le G B(Q(Payment.inputs pool)))(old_price:le G oldU(Q(Payment.inputs pool)))
 (edge_price:le G eu(Q pool))(positive:le G(Succ Zero)pool)(go:use G n U B oldY pool Z):derives G Z.
Proof.
 pose(X:=Stage.width V W pool).
 eapply(Donor.aux G X);intros J f m P K raw1 six1.
 pose proof(m _ M)as raw0;pose proof(m _ S)as six0;rewrite model_rename in raw0;rewrite model_ren in six0.
 pose proof(m _ op)as typed0;unfold typed in typed0;rewrite fact_rename in typed0;cbn [map]in typed0;rewrite AgreementProductView.product_ren in typed0.
 pose proof(m _ old_cut)as cut;unfold Receive.cut in cut;rewrite fact_rename in cut.
 pose proof(m _ edge)as path;rewrite Stage.edge_ren in path.
 assert(room:le J(Stage.width(rn f V)(rn f W)(rn f pool))(rn f X)).
 { unfold X;rewrite Stage.width_ren;apply reflexive. }
 pose(out:=Stage.at_receiver J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f pool)
  raw0 six0 raw1 six1 room room typed0 cut path(m _ u_price)(m _ body_price)(m _ old_price)(m _ edge_price)(m _ positive)).
 eapply(Output.read _ _ _ _ _ _ _ _ _ _ _ out);intros I j move T l r ep c cl cr eqn tp yp epfee.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(move _ raw1)as orig;pose proof(move _ six1)as joint;rewrite model_rename in orig;rewrite model_ren in joint.
 repeat rewrite ArithmeticEquality.rename_term_comp in c;repeat rewrite ArithmeticEquality.rename_term_comp in cl;
 repeat rewrite ArithmeticEquality.rename_term_comp in cr;repeat rewrite ArithmeticEquality.rename_term_comp in eqn.
 change(le I T(Q(Payment.written(rn j(rn f pool)))))in tp.
 change(le I(rn j(rn f oldY))(Q(Payment.written(rn j(rn f pool)))))in yp.
 change(le I ep(Q(Payment.written(rn j(rn f pool)))))in epfee.
 repeat rewrite ArithmeticEquality.rename_term_comp in tp;repeat rewrite ArithmeticEquality.rename_term_comp in yp;
 repeat rewrite ArithmeticEquality.rename_term_comp in epfee.
 cbn [rn]in orig,joint;repeat rewrite ArithmeticEquality.rename_term_comp in orig;repeat rewrite ArithmeticEquality.rename_term_comp in joint.
 exact(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) _ _ _ _ T l r ep orig joint c cl cr eqn tp yp epfee).
Qed.
Print Assumptions at_receiver.
Print Assumptions from_operator.
