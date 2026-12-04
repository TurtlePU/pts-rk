(** Specialize original equality slots to selected endpoint occurrences.
    The separate shape equalities record precisely which full tags must be
    recovered by source inspection through any enclosing conversions. *)
From ManuscriptSourceSix Require Export WrittenEndpoints.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunctionViews.
From ManuscriptArithmeticEquations Require AgreementScope.
From AgreementIntegration Require AgreementApplicationBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation TPi':=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation ap:=(binary TApp).
Local Abbreviation sel:=SignedFamily.selected. Local Abbreviation full:=SignedFamily.full. Local Abbreviation er:=SignedFamily.erased.
Definition at_shape G e t a s (P:derives G(sel e t a))(E:derives G(Eq(full a)s)):=
 ErasureFunctionViews.transport_input G(e 3)(e 4)(e 7)(full a)(er a)(e 7)s (eq_reflexivity _ _) E(SignedReflexivity.erasure _ _ _ _ P).
Theorem tag14 G e S H W R V K n d C A B f g u v p q b1 c1 b2 c2 fs gs us vs x y
 (F:=SignedGraft.ctx e S H R(Succ W)n d C)
 (goals:=[ej d C f g(TPi' A B);ej d C u v A])
 (src:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))(raw:derives G(model W R(Succ W)))
 (original:derives G(SignedOriginal.original F))(children:derives G(SignedOriginal.kids F [p;q] goals))
 (operator:derives G(claim F b1 c1 p f g(TPi' A B)))(operand:derives G(claim F b2 c2 q u v A))
 (fs0:derives G(sel F f fs))(gs0:derives G(sel F g gs))(us0:derives G(sel F u us))(vs0:derives G(sel F v vs))
 (fsize:SignedFamily.fits G b1 fs gs)(usize:SignedFamily.fits G b2 us vs)
 (left:derives G(sel F(ap f u)x))(right:derives G(sel F(ap g v)y))
 (left_shape:derives G(Eq(full x)(ap(full fs)(full us))))(right_shape:derives G(Eq(full y)(ap(full gs)(full vs))))
 (reserve:derives G(Le(Receiver.raw_width S)W))(space:derives G(Le(Receiver.width S)V)):
 derives G(answer(SignedGraft.ctx e V K R(Succ W)n d C)(Receiver.width S)(er x)(er y)).
Proof.
 pose(read_slot:=SignedChildren.physical G(e 0)(e 1)[p;q]goals).
 pose(fl:=imp_elim _ _ _ operator(read_slot 0 eq_refl ltac:(cbn;lia) original children)).
 pose(al:=imp_elim _ _ _ operand(read_slot 1 eq_refl ltac:(cbn;lia) original children)).
 eapply WrittenEndpoints.applications;[exact src|exact dst|exact raw|exact(at_shape _ _ _ _ _ left left_shape)|
 exact(at_shape _ _ _ _ _ right right_shape)|exact(SignedReflexivity.erasure _ _ _ _ fs0)|exact(SignedReflexivity.erasure _ _ _ _ gs0)|
 exact(SignedReflexivity.erasure _ _ _ _ us0)|exact(SignedReflexivity.erasure _ _ _ _ vs0)|exact(scopes _ _ _ _ us0)|exact(scopes _ _ _ _ gs0)|
 exact reserve|exact space|exact(SignedFamily.read _ _ _ _ _ _ _ _ fl fsize fs0 gs0)|exact(SignedFamily.read _ _ _ _ _ _ _ _ al usize us0 vs0)].
Qed.
Theorem tag13 G e S H W R V K n d ds C A N B t u a b p q z bb cap l r x y left_ann right_ann
 (F:=SignedGraft.ctx e S H R(Succ W)n d C)
 (C1:=binary GExtend C A)
 (body:=SignedGraft.ctx e S H R(Succ W)(Succ n)ds C1)
 (goals:=[ej d C A N(unary TSort a);ej ds C1 t u B;tj ds C1 B(unary TSort b)])
 (src:derives G(TypingProgram.model S R(Succ W)H))(dst:derives G(TypingProgram.model V R(Succ W)K))(raw:derives G(model W R(Succ W)))
 (original:derives G(SignedOriginal.original F))(children:derives G(SignedOriginal.kids F [p;q;z] goals))
 (ih:derives G(claim body bb cap q t u B))(L:derives G(sel body t l))(Q:derives G(sel body u r))
 (bounds:SignedFamily.fits G bb l r)(X:derives G(sel F(lam A t)x))(Y:derives G(sel F(lam N u)y))
 (left_shape:derives G(Eq(full x)(lam left_ann(full l))))(right_shape:derives G(Eq(full y)(lam right_ann(full r))))
 (grow:derives G(Le S V))(digits:derives G(Le(AgreementScope.scope_width 5)W))
 (reserve:derives G(Le(SignedApplication.base S TypingProgram.dummy)W))
 (space:derives G(Le(AgreementApplicationBudget.receiver(SignedApplication.cap S TypingProgram.dummy))V)):
 derives G(answer(SignedGraft.ctx e V K R(Succ W)n d C)(SignedApplication.cap S TypingProgram.dummy)(er x)(er y)).
Proof.
 pose(child:=SignedChildren.physical G(e 0)(e 1)[p;q;z]goals 1 eq_refl ltac:(cbn;lia) original children).
 pose(eqns:=imp_elim _ _ _ ih child).
 eapply WrittenEndpoints.lambdas;[exact src|exact dst|exact raw|exact(at_shape _ _ _ _ _ X left_shape)|
 exact(at_shape _ _ _ _ _ Y right_shape)|exact(SignedReflexivity.erasure _ _ _ _ L)|exact(SignedReflexivity.erasure _ _ _ _ Q)|
 exact grow|exact digits|exact reserve|exact space|exact(SignedFamily.read _ _ _ _ _ _ _ _ eqns bounds L Q)].
Qed.
Print Assumptions tag14.
Print Assumptions tag13.
