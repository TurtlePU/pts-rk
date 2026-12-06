(** Two-sided application uses the same elementary receiver for every
    pair of signed rows of width S, including hidden proof witnesses. *)
From ManuscriptSourceSix Require Export BinderSigned.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticShiftEnvelopes ArithmeticExponentLaws ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation ap:=(binary TApp).
Local Abbreviation frame:=SignedApplication.frame.
Definition raw_width S:=SignedApplication.base S S.
Definition bound S:=SignedApplication.cap S S.
Definition width S:=receiver(bound S).
Lemma width_ren S f:rn f(width S)=width(rn f S).
Proof. unfold width,receiver,bound,SignedApplication.cap,raw_width,SignedApplication.base;rewrite !price_ren,cap_ren,price_ren;reflexivity. Qed.
Lemma cap_mono G S u (small:derives G(Le u S)):derives G(Le(SignedApplication.cap S u)(bound S)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticShiftEnvelopes.monotone;[|apply reflexive].
 apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionOrder.monotone;[apply reflexive|exact small]]. Qed.
Lemma base_fits G S:derives G(Le(raw_width S)(bound S)).
Proof. exact(AgreementApplicationBudget.bound _ _ _ _ (base_fund G (raw_width S) S (raw_width S)(reflexive _ _))). Qed.
Lemma limit_fits G n S f g u v
 (N:derives G(Le n S))(F:derives G(Le f S))(H:derives G(Le g S))(U:derives G(Le u S))(V:derives G(Le v S)):
 derives G(Le(Workspace.price(SignedApplication.limit S n f g u v))(width S)).
Proof.
 pose(cap0:=base_fits G S).
 assert(step:derives G(Le(Workspace.price S)(bound S))).
 { eapply transitive;[|exact cap0];apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionCancellation.extend_right. }
 assert(nodes:forall a b,derives G(Le a S)->derives G(Le b S)->derives G(Le(ap a b)(bound S))).
 { intros a b A B;eapply transitive;[exact(app_bound G S false a b A B)|exact step]. }
 pose(slots:=SignedRows.regs(SignedApplication.sizes S n f g u v)).
 assert(C:Workspace.small G slots(bound S)).
 { intros [|[|[|[|[|[|i]]]]]].
   - eapply transitive;[exact N|eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact step]].
   - exact(nodes _ _ F U).
   - exact(nodes _ _ H U).
   - exact(nodes _ _ H V).
   - apply cap_mono,U.
   - apply cap_mono,H.
   - destruct i;apply zero. }
 assert(paid:derives G(Le(SignedApplication.limit S n f g u v)(Workspace.price(bound S)))).
 { change(derives G(Le(subst_term slots(codes[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]))(Workspace.price(bound S)))).
   apply Workspace.pay;[vm_compute;lia|exact C]. }
 eapply transitive;[apply(ArithmeticTermTowerBounds.monotone 256);exact paid|].
 eapply transitive;apply(ArithmeticTermTowerBounds.increasing 256).
Qed.
Lemma widen G e cap T x y (ans:derives G(answer e cap x y))(inc:derives G(Le cap T)):derives G(answer e T x y).
Proof. eapply open_answer;[exact ans|]. intros J f mv w small row;rewrite answer_ren.
 eapply SignedFamily.write;[exact row|exact(transitive _ _ _ _ small(mv _ inc))]. Qed.
Theorem application G S H W R V K n p q f g u v
 (src:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(grow:derives G(Le S V))
 (a_scope:derives G(scope R W n u))(f_scope:derives G(scope R W n g))
 (reserve:derives G(Le(raw_width S)W))(space:derives G(Le(width S)V))
 (left:derives G(row S H n p f g))(right:derives G(row S H n q u v)):
 derives G(answer(frame V K R(Succ W)n)(width S)(ap f u)(ap g v)).
Proof.
 pose(r:=fun j=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ j right)).
 pose(l:=fun j=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ j left)).
 pose(fit:=limit_fits _ _ _ _ _ _ _ (l 0)(l 2)(l 3)(r 2)(r 3)).
 assert(base_room:forall side,derives G(Le side S)->derives G(Le(SignedApplication.base S side)W)).
 { intros side h;eapply transitive;[|exact reserve]. apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionOrder.monotone;[apply reflexive|exact h]. }
 assert(map_room:forall side,derives G(Le side S)->derives G(Le(receiver(SignedApplication.cap S side))V)).
 { intros side h;eapply transitive;[|exact space];unfold width,receiver;do 4 apply ArithmeticTermTowerBounds.monotone;apply cap_mono,h. }
 eapply widen;[|exact fit]. eapply SignedApplication.binary_application;[exact src|exact dst|exact raw|exact grow|exact a_scope|exact f_scope|
 exact(base_room _ (r 2))|exact(base_room _ (l 3))|exact(map_room _ (r 2))|exact(map_room _ (l 3))|
 exact(transitive _ _ _ _ fit space)|exact left|exact right].
Qed.
Print Assumptions limit_fits.
Print Assumptions application.
Lemma includes G S V (room:derives G(Le(width S)V)):derives G(Le S V).
Proof. eapply transitive;[|exact room];eapply transitive;[|apply(ArithmeticTermTowerBounds.increasing 256)].
 eapply transitive;[|apply(ArithmeticTermTowerBounds.increasing 256)];eapply transitive;[|apply(ArithmeticTermTowerBounds.increasing 256)].
 eapply transitive;[|apply(ArithmeticTermTowerBounds.increasing 256)];eapply transitive;[|apply base_fits].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply(ArithmeticTermTowerBounds.increasing 256)].
Qed.
Lemma application_answers G S H W R V K n c1 c2 f g u v
 (src:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(a_scope:derives G(scope R W n u))(f_scope:derives G(scope R W n g))
 (reserve:derives G(Le(raw_width S)W))(space:derives G(Le(width S)V))
 (left:derives G(answer(frame S H R(Succ W)n)c1 f g))(right:derives G(answer(frame S H R(Succ W)n)c2 u v)):
 derives G(answer(frame V K R(Succ W)n)(width S)(ap f u)(ap g v)).
Proof.
 eapply open_answer;[exact left|]. intros J h mv p _ l;rewrite answer_ren,width_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ right)as second;rewrite answer_ren in second.
 eapply open_answer;[exact second|]. intros D j move q _ r;rewrite answer_ren,width_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose(push:=fun A (b:derives G A)=>move _ (mv _ b)).
 pose proof(push _ src)as M;pose proof(push _ dst)as T;rewrite !TypingViews.model_ren in M,T.
 pose proof(push _ raw)as O;rewrite !model_rename in O.
 pose proof(push _ a_scope)as au;pose proof(push _ f_scope)as fg;unfold scope in au,fg;rewrite !fact_rename in au,fg.
 pose proof(push _ reserve)as paid;cbn[rename_formula]in paid;unfold raw_width,SignedApplication.base in paid;rewrite !price_ren in paid.
 pose proof(push _ space)as max;cbn[rename_formula]in max;rewrite !width_ren in max.
 pose proof(move _ l)as op;unfold SignedRows.row in op;rewrite fact_rename in op.
 eapply application;[exact M|exact T|exact O|apply includes;exact max|exact au|exact fg|exact paid|exact max|exact op|exact r].
Qed.
Print Assumptions application_answers.
