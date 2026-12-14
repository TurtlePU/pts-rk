(** Detect the symbolic Church redex inside an accepted Code row. The
    remaining substitution premise uses its two actual erased inputs. *)
From ManuscriptSourceSix Require Export PhysicalCongruence.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptArithmeticTyping Require ErasureFunction TypingProgram TypingViews.
From ManuscriptArithmeticEquations Require AgreementScope.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation ap:=(binary TApp).
Local Abbreviation dummy:=TypingProgram.dummy.
Lemma redex G S H W R n A B U b u x
 (joint:derives G(TypingProgram.model S R(Succ W)H))(raw:derives G(model W R(Succ W)))
 (parent:derives G(erases S H n(ap(lam A B)U)x))(body:derives G(erases S H(Succ n)B b))(argument:derives G(erases S H n U u)):
 derives G(Eq(SignedRows.redex dummy b u)x).
Proof.
 eapply(inspect_shape G S R(Succ W)H n eapp(SignedRows.regs[Zero;lam A B;U])x _ joint parent).
 intros J f a mv N I O [C _];pose proof(mv _ joint)as M;rewrite TypingViews.model_ren in M.
 pose proof(mv _ raw)as R1;rewrite model_rename in R1.
 pose proof(mv _ body)as b0;pose proof(mv _ argument)as u0;rewrite erases_ren in b0,u0.
 pose proof(ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ I)as P.
 change(derives J(Eq(a 1)(rn f(lam A B))))in P;rewrite ArithmeticBinaryConstructors.binary_rename in P.
 pose(L:=transport_input _ _ _ _ _ _ _ _ N P(C 0 _ _ eq_refl)).
 pose(U1:=transport_input _ _ _ _ _ _ _ _ N (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ I)(C 1 _ _ eq_refl)).
 cbn[rename_formula];unfold SignedRows.redex;rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply transitivity;[|exact O];apply ArithmeticBinaryConstructors.binary_equal.
 - exact(WrittenEndpoints.lambda_value _ _ _ _ _ _ _ _ _ _ M R1 L b0).
 - exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ M R1 u0 U1).
Qed.
Theorem selected G e S H W R V K n d ds C A b u contractum left right body arg fullA
 (F:=SignedGraft.ctx e S H R(Succ W)n d C)
 (source:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))(raw:derives G(model W R(Succ W)))
 (L:derives G(SignedFamily.selected F(ap(lam A b)u)left))(Y:derives G(SignedFamily.selected F contractum right))
 (body_site:derives G(SignedFamily.selected(SignedGraft.ctx e S H R(Succ W)(Succ n)ds(binary GExtend C A))b body))
 (arg_site:derives G(SignedFamily.selected F u arg))
 (shape:derives G(Eq(SignedFamily.full left)(ap(lam fullA(SignedFamily.full body))(SignedFamily.full arg))))
 (sub:derives G(fact R(Succ W)Substitute[Zero;erased arg;erased body;erased right]))
 (digits:derives G(Le(AgreementScope.scope_width 5)W))(reserve:derives G(Le(SignedApplication.base S dummy)W))
 (space:derives G(Le(SignedRows.beta_cost n dummy(erased body)(erased arg)(erased right))V)):
 derives G(answer(SignedGraft.ctx e V K R(Succ W)n d C)V(erased left)(erased right)).
Proof.
 pose(parent:=PhysicalCongruence.at_shape _ _ _ _ _ L shape).
 pose(B:=SignedReflexivity.erasure _ _ _ _ body_site);pose(U:=SignedReflexivity.erasure _ _ _ _ arg_site).
 pose(match0:=redex _ _ _ _ _ _ _ _ _ _ _ _ source raw parent B U).
 pose(D:=WrittenEndpoints.dummy_scope G W R S n raw(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 parent)) reserve digits).
 pose(tick:=SignedRows.beta _ _ _ _ _ _ _ _ _ _ dst D (scopes _ _ _ _ body_site)(scopes _ _ _ _ arg_site) sub space).
 eapply WrittenEndpoints.move_start;[eapply SignedFamily.write;[exact tick|exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 tick))]|exact match0].
Qed.
Print Assumptions redex.
Print Assumptions selected.
