(** The returned existential is bounded solely by the price of the fixed
    side and the price of the source proof. The scratch models can be larger. *)
From ManuscriptSourceSix Require Import BinderSigned.
From ManuscriptPricedLift Require Import Packet.
From ManuscriptPricedLift Require Walk Profile.
From AgreementIntegration Require Import AgreementSignedInduction AgreementApplicationResult AgreementApplicationBudget.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassObservation ArithmeticRelativeModelCarrier
 ArithmeticPositiveMonotonicity ArithmeticFormulaActions ArithmeticDigitSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition inside k n:=match k with Packet.body=>Succ n|_=>n end.
Definition answer V K n bound x y:=BEx bound (SignedRows.row(sh V)(sh K)(sh n)(Var 0)(sh x)(sh y)).
Lemma answer_ren V K n b x y f:rename_formula f(answer V K n b x y)=answer(rn f V)(rn f K)(rn f n)(rn f b)(rn f x)(rn f y).
Proof. unfold answer,BEx,SignedRows.row;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G V K n b x y w (key:derives G(Le w b))(edge:derives G(SignedRows.row V K n w x y)):
 derives G(answer V K n b x y).
Proof. exact(SignedFamily.write G(SignedApplication.frame V K Zero Zero n)b x y w edge key). Qed.
Lemma open_answer G V K n b x y Z (packet:derives G(answer V K n b x y))
 (use:forall J f,TypingViews.moves G J f->forall w,derives J(Le w(rn f b))->
 derives J(SignedRows.row(rn f V)(rn f K)(rn f n)w(rn f x)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof. exact(SignedFamily.open_answer G(SignedApplication.frame V K Zero Zero n)b x y Z packet use). Qed.
Theorem lift G k S H R W V K side n e s t d h
 (old:derives G(TypingProgram.model S R(Succ W)H))(target:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(grow:derives G(Le S V))
 (original_room:derives G(Le(Workspace.price(Add S side))W))
 (room:derives G(Le(receiver(capacity(Workspace.price(Add S side)) S))V))
 (sc:derives G(scope R W n side))(edge:derives G(SignedRows.row S H(inside k n)e s t))
 (side_price:derives G(Le side(Double.ceiling d)))(edge_price:derives G(Le e(Double.ceiling h))):
 derives G(answer V K n(Profile.limit d h)(plug k side s)(plug k side t)).
Proof.
 pose(p:=SignedRows.regs[S;H;R;Succ W;V;K;W;side;n;d;h]);pose(x:=SignedRows.regs[e;inside k n;s;t]).
 assert(C:derives G(Packet.bank p)).
 { apply and_intro;[apply and_intro;[|exact sc]|exact side_price].
   repeat apply and_intro;first[exact target|exact raw|apply eq_reflexivity|exact grow|exact original_room|exact room|
   eapply(ArithmeticRelativeModelCarrier.included_models G TypingProgram.program);[exact grow|apply reflexive|
   unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact old|exact target]]. }
 pose proof(signed_induction(Packet.invariant k)(Packet.bank Var)(Packet.small k)(Walk.handlers k) G p x old
  ltac:(rewrite Packet.bank_sub;exact C) edge)as proof.
 rewrite Packet.value in proof.
 assert(g:derives G(guard k p(inside k n)))by(destruct k;[apply eq_reflexivity|exact sc|exact sc]).
 pose(P:=imp_elim _ _ _(imp_elim _ _ _ proof edge)g).
 eapply (Packet.opening G k p (inside k n)e s t _ P);intros J f w mv _ small row.
 rewrite answer_ren,Profile.limit_ren,!plug_ren.
 apply(put _ _ _ _ _ _ _ w);[exact(Profile.use J _ _ _ _ (rn f h)small(reflexive _ _)(mv _ edge_price))|].
 destruct k;exact row.
Qed.
Print Assumptions lift.
