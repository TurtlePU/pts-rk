(** Lift both changing children, then write one ETrans at the literal
    intermediate application. All three rows use the same destination. *)
From ManuscriptSourceSix Require Import BinderSigned.
From ManuscriptPricedLift Require Endpoint Packet Profile.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticStructuralCallBounds ArithmeticTypedSourceApplicationRules
 ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation Q:=Double.ceiling. Local Abbreviation steps:=Storage.steps.
Local Abbreviation ap:=(binary TApp).
Definition fee n a x y z:=SignedRows.price[n;Q a;Q a;x;y;z].
Lemma fee_ren n a x y z f:rn f(fee n a x y z)=fee(rn f n)(rn f a)(rn f x)(rn f y)(rn f z).
Proof. unfold fee,SignedRows.price,SignedRows.seed,Workspace.price;
 rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma join G V K R m n a x y z w v (model:derives G(TypingProgram.model V R m K))
 (room:derives G(Le(fee n a x y z)V))(W:derives G(Le w(Q a)))(U:derives G(Le v(Q a)))
 (l:derives G(SignedRows.row V K n w x y))(r:derives G(SignedRows.row V K n v y z)):
 derives G(Endpoint.answer V K n(Q(steps 14 a))x z).
Proof.
 apply(Endpoint.put _ _ _ _ _ _ _ (binary ETrans w v)).
 - apply(Double.join G(steps 7 a));[eapply transitive;[apply Profile.atom_room|apply(Double.bump 4)]|exact(Double.join _ _ _ _ W U)].
 - apply(SignedRows.join _ _ _ _ _ _ _ _ _ _ _ model l r).
   eapply transitive;[|exact room];apply(ArithmeticTermTowerBounds.monotone 256).
   unfold SignedRows.seed;cbn [codes];do 3(apply ArithmeticStructuralCallBounds.pair_monotone;[first[apply reflexive|assumption]|]);apply reflexive.
Qed.
Theorem packets G V K R m n a x y z (model:derives G(TypingProgram.model V R m K))
 (room:derives G(Le(fee n a x y z)V))
 (l:derives G(Endpoint.answer V K n(Q a)x y))(r:derives G(Endpoint.answer V K n(Q a)y z)):
 derives G(Endpoint.answer V K n(Q(steps 14 a))x z).
Proof.
 eapply Endpoint.open_answer;[exact l|];intros J f mv w W L.
 pose proof(mv _ r)as rr;rewrite Endpoint.answer_ren in rr.
 pose proof(mv _ model)as m1;rewrite TypingViews.model_ren in m1.
 pose proof(mv _ room)as c1;cbn [rename_formula]in c1;rewrite fee_ren in c1.
 rewrite Endpoint.answer_ren;eapply Endpoint.open_answer;[exact rr|];intros D g mo v U T.
 pose proof(mo _ m1)as m2;rewrite TypingViews.model_ren in m2.
 pose proof(mo _ c1)as c2;cbn [rename_formula]in c2;rewrite fee_ren in c2.
 pose proof(mo _ L)as L2;change (derives D(rename_formula g(row(rn f V)(rn f K)(rn f n)w(rn f x)(rn f y))))in L2;rewrite row_ren in L2.
 rewrite Endpoint.answer_ren;exact(join D _ _ _ _ _ (rn g(rn f a))_ _ _ _ _ m2 c2(mo _ W)U L2 T).
Qed.
Definition exponent d h:=steps 24(Profile.base d h).
Theorem both G S H R W V K n f g u v e j d h
 (old:derives G(TypingProgram.model S R(Succ W)H))(target:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(grow:derives G(Le S V))
 (wu:derives G(Le(Workspace.price(Add S u))W))(wg:derives G(Le(Workspace.price(Add S g))W))
 (vu:derives G(Le(receiver(capacity(Workspace.price(Add S u))S))V))
 (vg:derives G(Le(receiver(capacity(Workspace.price(Add S g))S))V))
 (final_room:derives G(Le(fee n(exponent d h)(ap f u)(ap g u)(ap g v))V))
 (su:derives G(scope R W n u))(sg:derives G(scope R W n g))
 (op:derives G(SignedRows.row S H n e f g))(arg:derives G(SignedRows.row S H n j u v))
 (u0:derives G(Le u(Q d)))(g0:derives G(Le g(Q d)))(e0:derives G(Le e(Q h)))(j0:derives G(Le j(Q h))):
 derives G(Endpoint.answer V K n (Q(steps 14(exponent d h)))(ap f u)(ap g v)).
Proof.
 exact(packets G V K R(Succ W)n(exponent d h)(ap f u)(ap g u)(ap g v)target final_room
  (Endpoint.lift G Packet.left S H R W V K u n e f g d h old target raw grow wu vu su op u0 e0)
  (Endpoint.lift G Packet.right S H R W V K g n j u v d h old target raw grow wg vg sg arg g0 j0)).
Qed.
Print Assumptions packets.
Print Assumptions both.
