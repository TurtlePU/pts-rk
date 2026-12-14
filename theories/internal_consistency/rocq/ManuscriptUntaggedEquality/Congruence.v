(** Two-sided application and abstraction congruence on independently
    selected sites of the zero-rank source translation. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import NodePair LogicalCases.
From ManuscriptSourceSix Require Receiver SignedApplication ChurchCongruence.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require AgreementApplicationBudget AgreementApplicationResult.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation dummy:=TypingProgram.dummy.
Definition lambda_bound S:=SignedApplication.cap S dummy.
Definition lambda_room S:=AgreementApplicationBudget.receiver(lambda_bound S).
Lemma lambda_bound_ren S f:rn f(lambda_bound S)=lambda_bound(rn f S).
Proof. unfold lambda_bound,SignedApplication.cap,SignedApplication.base;rewrite AgreementApplicationResult.cap_ren,fee_ren;reflexivity. Qed.
Lemma lambda_room_ren S f:rn f(lambda_room S)=lambda_room(rn f S).
Proof. unfold lambda_room,AgreementApplicationBudget.receiver;rewrite !fee_ren,lambda_bound_ren;reflexivity. Qed.
Theorem applications G e S H V K W R0 n x x' y y' p q (F:derives G(tables e))
 (old:derives G(TypingProgram.model S R0(Succ W)H))(new:derives G(TypingProgram.model V R0(Succ W)K))
 (target:derives G(model W R0(Succ W)))(inc:derives G(Le(e 2)W))
 (raw_room:derives G(Le(Receiver.raw_width S)W))(space:derives G(Le(Receiver.width S)V))
 (op:derives G(family e S H p n x x'))(arg:derives G(family e S H q n y y')):
 derives G(family e V K(Receiver.width S)n(node true x y)(node true x' y')).
Proof.
 apply introduce_nodes;[exact F|];intros J f t t' l r a b l' r' a' b' m L R.
 pose proof(m _ op)as op';pose proof(m _ arg)as arg';rewrite family_ren in op',arg'.
 pose proof(m _ old)as O;pose proof(m _ new)as N;rewrite TypingViews.model_ren in O,N.
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ F)))as orig;pose proof(m _ target)as raw;rewrite model_rename in orig,raw.
 pose(copy:=fun xs=>ArithmeticModelCarrier.original_fact J _ _ _ _ Scope xs(m _ inc)orig raw).
 pose proof(m _ raw_room)as rw;cbn[rename_formula]in rw;unfold Receiver.raw_width,SignedApplication.base in rw;rewrite fee_ren in rw.
 pose proof(m _ space)as sp;cbn[rename_formula]in sp;rewrite Receiver.width_ren in sp.
 pose(lop:=and_left _ _ _ L);pose(larg:=and_left _ _ _ (and_right _ _ _ L)).
 pose(rop:=and_left _ _ _ R);pose(rarg:=and_left _ _ _ (and_right _ _ _ R)).
 pose(first:=Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ op' lop rop).
 pose(second:=Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ arg' larg rarg).
 rewrite Receiver.width_ren. eapply retarget;[|exact(and_right _ _ _ (and_right _ _ _ L))|exact(and_right _ _ _ (and_right _ _ _ R))].
 exact(Receiver.application_answers J _ _ _ _ _ _ _ _ _ a a' b b' O N raw
  (copy _ (syntax _ _ _ _ _ _ larg))(copy _ (syntax _ _ _ _ _ _ rop))rw sp first second).
Qed.
Lemma under_lambda G S H W R V K n p a b
 (old:derives G(TypingProgram.model S R(Succ W)H))(new:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))
 (room:derives G(Le(SignedApplication.base S dummy)W))(space:derives G(Le(lambda_room S)V))
 (sc:derives G(fact R(Succ W)Scope[n;dummy]))(child:derives G(answer S H p(Succ n)a b)):
 derives G(answer V K(lambda_bound S)n(node false dummy a)(node false dummy b)).
Proof. exact(ChurchCongruence.abstract G S H R W V K n dummy p a b old new raw sc room space child).
Qed.
Theorem abstractions G e S H V K W R0 n x x' y y' p (F:derives G(tables e))
 (old:derives G(TypingProgram.model S R0(Succ W)H))(new:derives G(TypingProgram.model V R0(Succ W)K))
 (target:derives G(model W R0(Succ W)))(inc:derives G(Le(e 2)W))
 (room:derives G(Le(SignedApplication.base S dummy)W))(space:derives G(Le(lambda_room S)V))
 (body:derives G(family e S H p(Succ n)y y')):
 derives G(family e V K(lambda_bound S)n(node false x y)(node false x' y')).
Proof.
 apply introduce_nodes;[exact F|];intros J f t t' l r a b l' r' a' b' m L R.
 pose proof(m _ body)as B;rewrite family_ren in B.
 pose proof(m _ old)as O;pose proof(m _ new)as N;rewrite TypingViews.model_ren in O,N.
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ F)))as orig;pose proof(m _ target)as raw;rewrite model_rename in orig,raw.
 pose(copy:=fun xs=>ArithmeticModelCarrier.original_fact J _ _ _ _ Scope xs(m _ inc)orig raw).
 pose proof(m _ room)as rw;cbn[rename_formula]in rw;unfold SignedApplication.base in rw;rewrite fee_ren in rw.
 pose proof(m _ space)as sp;cbn[rename_formula]in sp;rewrite lambda_room_ren in sp.
 pose(lbody:=and_left _ _ _ (and_right _ _ _ L));pose(rbody:=and_left _ _ _ (and_right _ _ _ R)).
 pose(child:=Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ B lbody rbody).
 rewrite lambda_bound_ren. eapply retarget;[|exact(and_right _ _ _ (and_right _ _ _ L))|exact(and_right _ _ _ (and_right _ _ _ R))].
 exact(under_lambda J _ _ _ _ _ _ _ _ b b' O N raw rw sp(copy _ (and_left _ _ _ L))child).
Qed.
Print Assumptions applications.
Print Assumptions abstractions.
