(** The lambda inversion and closed annotation scope from WrittenEndpoints,
    specialized here to the registered symbolic pass libraries. *)
From ManuscriptSourceSix Require Import Receiver.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptArithmeticTyping Require ErasureFunction TypingProgram TypingViews.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require AgreementApplicationResult AgreementApplicationBudget.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation ap:=(binary TApp).
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation frame:=SignedApplication.frame.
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
