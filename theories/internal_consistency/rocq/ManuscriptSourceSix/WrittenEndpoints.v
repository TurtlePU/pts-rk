(** Identify the actual outputs of the erasure graph on applications and
    lambdas. Domain annotations may differ between the two lambdas. *)
From ManuscriptSourceSix Require Export Receiver SignedReflexivity.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptArithmeticTyping Require ErasureFunction TypingProgram TypingViews.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require AgreementApplicationResult AgreementApplicationBudget.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation ap:=(binary TApp).
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation frame:=SignedApplication.frame.
Lemma application_value G S H W R n F U f u y
 (joint:derives G(TypingProgram.model S R(Succ W)H))(raw:derives G(model W R(Succ W)))
 (parent:derives G(erases S H n(ap F U)y))(operator:derives G(erases S H n F f))(operand:derives G(erases S H n U u)):
 derives G(Eq(ap f u)y).
Proof.
 eapply(inspect_shape G S R(Succ W)H n eapp (SignedRows.regs[Zero;F;U])y _ joint parent).
 intros J j a mv N I O [C _];pose proof(mv _ joint)as M;rewrite TypingViews.model_ren in M.
 pose proof(mv _ raw)as Raw;rewrite model_rename in Raw.
 pose proof(mv _ operator)as L;pose proof(mv _ operand)as Q;rewrite erases_ren in L,Q.
 pose(fl:=ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ I).
 pose(fu:=ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ I).
 pose(first:=transport_input _ _ _ _ _ _ _ _ N fl(C 0 _ _ eq_refl));pose(second:=transport_input _ _ _ _ _ _ _ _ N fu(C 1 _ _ eq_refl)).
 cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply transitivity;[|exact O];apply ArithmeticBinaryConstructors.binary_equal;
 first[exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ M Raw L first)|exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ M Raw Q second)].
Qed.
Lemma lambda_value G S H W R n A T t y
 (joint:derives G(TypingProgram.model S R(Succ W)H))(raw:derives G(model W R(Succ W)))
 (parent:derives G(erases S H n(lam A T)y))(body:derives G(erases S H(Succ n)T t)):
 derives G(Eq(lam dummy t)y).
Proof.
 eapply(inspect_shape G S R(Succ W)H n elam (SignedRows.regs[Zero;A;T])y _ joint parent).
 intros J j a mv N I O [C _];pose proof(mv _ joint)as M;rewrite TypingViews.model_ren in M.
 pose proof(mv _ raw)as Raw;rewrite model_rename in Raw.
 pose proof(mv _ body)as B;rewrite erases_ren in B.
 pose(ft:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ I).
 pose(child:=transport_input _ _ _ _ _ _ _ _ (ArithmeticEquality.successor _ _ _ N) ft(C 1 _ _ eq_refl)).
 cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply transitivity;[|exact O];apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|].
 exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ M Raw B child).
Qed.
Lemma move_start G e cap x y z (P:derives G(answer e cap x y))(same:derives G(Eq x z)):derives G(answer e cap z y).
Proof.
 pose proof(eq_subst G x z (answer(SignedFamily.act shift_term e)(shift_term cap)(Var 0)(shift_term y)))as transport.
 unfold inst in transport;rewrite !answer_sub,!instantiate_shift_term in transport;unfold answer,SignedFamily.act in transport;cbn beta in transport.
 rewrite !instantiate_shift_term in transport;exact(transport same P).
Qed.
Theorem applications G S H W R V K n c1 c2 F T U J f t u j x y
 (src:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))(raw:derives G(model W R(Succ W)))
 (left:derives G(erases S H n(ap F U)x))(right:derives G(erases S H n(ap T J)y))
 (ff:derives G(erases S H n F f))(tt:derives G(erases S H n T t))(uu:derives G(erases S H n U u))(jj:derives G(erases S H n J j))
 (scu:derives G(fact R(Succ W)Scope[n;u]))(sct:derives G(fact R(Succ W)Scope[n;t]))
 (reserve:derives G(Le(Receiver.raw_width S)W))(space:derives G(Le(Receiver.width S)V))
 (op:derives G(answer(frame S H R(Succ W)n)c1 f t))(arg:derives G(answer(frame S H R(Succ W)n)c2 u j)):
 derives G(answer(frame V K R(Succ W)n)(Receiver.width S)x y).
Proof.
 pose(l:=application_value _ _ _ _ _ _ _ _ _ _ _ src raw left ff uu).
 pose(r:=application_value _ _ _ _ _ _ _ _ _ _ _ src raw right tt jj).
 pose(p:=Receiver.application_answers _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst raw scu sct reserve space op arg).
 exact(SignedReflexivity.move_end _ _ _ _ _ _ (move_start _ _ _ _ _ _ p l) r).
Qed.
Lemma dummy_scope G W R S n (raw:derives G(model W R(Succ W)))(depth:derives G(Le n S))
 (reserve:derives G(Le(SignedApplication.base S dummy)W))(digits:derives G(Le(AgreementScope.scope_width 5)W)):
 derives G(fact R(Succ W) Scope[n;dummy]).
Proof.
 eapply(ArithmeticScopeConstructors.leaf G false W R n(nc 2)(numeral 2)raw);[apply(AgreementScope.natural_row G 5 W R raw digits);vm_compute;lia|apply eq_reflexivity|].
 eapply transitive;[|exact reserve]. pose(v:=SignedRows.regs[n;dummy]).
 change(derives G(Le(subst_term v(invoke Scope[Var 0;Var 1]))(SignedApplication.base S dummy))).
 apply Workspace.pay;[vm_compute;lia|]. intros [|[|i]];first[eapply transitive;[exact depth|apply ArithmeticAdditionCancellation.extend_right]|
 apply ArithmeticDigitBounds.extend_left|destruct i;apply zero].
Qed.
Theorem lambdas G S H W R V K n cap A B T U t u x y
 (src:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))(raw:derives G(model W R(Succ W)))
 (left:derives G(erases S H n(lam A T)x))(right:derives G(erases S H n(lam B U)y))
 (ltree:derives G(erases S H(Succ n)T t))(rtree:derives G(erases S H(Succ n)U u))
 (grow:derives G(Le S V))(digits:derives G(Le(AgreementScope.scope_width 5)W))
 (reserve:derives G(Le(SignedApplication.base S dummy)W))(space:derives G(Le(AgreementApplicationBudget.receiver(SignedApplication.cap S dummy))V))
 (body:derives G(answer(frame S H R(Succ W)(Succ n))cap t u)):
 derives G(answer(frame V K R(Succ W)n)(SignedApplication.cap S dummy)x y).
Proof.
 pose(l:=lambda_value _ _ _ _ _ _ _ _ _ _ src raw left ltree);pose(r:=lambda_value _ _ _ _ _ _ _ _ _ _ src raw right rtree).
 eapply SignedReflexivity.move_end;[|exact r]. eapply move_start;[|exact l].
 eapply open_answer;[exact body|]. intros J f mv p _ child;rewrite answer_ren;unfold SignedApplication.cap,SignedApplication.base;rewrite AgreementApplicationResult.cap_ren,price_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ src)as M;pose proof(mv _ dst)as O;rewrite TypingViews.model_ren in M,O.
 pose proof(mv _ raw)as R1;rewrite model_rename in R1.
 pose proof(mv _ reserve)as P;cbn[rename_formula]in P;unfold SignedApplication.base in P;rewrite price_ren in P.
 pose proof(mv _ space)as P2;cbn[rename_formula]in P2;unfold AgreementApplicationBudget.receiver,SignedApplication.cap,SignedApplication.base in P2;
 rewrite !price_ren,AgreementApplicationResult.cap_ren,price_ren in P2.
 pose(scope:=dummy_scope G W R S n raw(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 left)) reserve digits).
 pose proof(mv _ scope)as sc;rewrite fact_rename in sc.
 pose(proof:=BinderSigned.lambda_body _ _ _ _ _ _ _ dummy (rn f n) p (rn f t)(rn f u) M O R1 (mv _ grow) P P2 child sc).
 eapply (SignedApplication.forget _ _ (rn f S));[exact proof|exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 child))|apply reflexive].
Qed.
Print Assumptions application_value.
Print Assumptions lambda_value.
Print Assumptions applications.
Print Assumptions lambdas.
