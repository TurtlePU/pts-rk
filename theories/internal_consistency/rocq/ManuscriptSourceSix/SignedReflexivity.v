(** Only equality of the two selected full tags is required at original
    reflexivity. Erasure functionality and the written ERefl are derived. *)
From ManuscriptSourceSix Require Export SignedOriginal.
From ManuscriptArithmeticTyping Require ErasureFunction ErasureFunctionViews TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma erasure G e t a (P:derives G(SignedFamily.selected e t a)):
 derives G(SignedRows.er(e 3)(e 4)(e 7)(full a)(erased a)).
Proof. exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ P))). Qed.
Lemma move_end G e cap x y z (P:derives G(answer e cap x y))(same:derives G(Eq y z)):derives G(answer e cap x z).
Proof.
 pose proof(eq_subst G y z (answer(act shift_term e)(shift_term cap)(shift_term x)(Var 0)))as transport.
 unfold inst in transport;rewrite !answer_sub,!instantiate_shift_term in transport;unfold answer,act in transport;cbn beta in transport.
 rewrite !instantiate_shift_term in transport;exact(transport same P).
Qed.
Theorem at_sites G e W B t a b (resources:local G e B)
 (joint:derives G(TypingProgram.model(e 3)(e 5)(Succ W)(e 4)))(raw:derives G(model W(e 5)(Succ W)))
 (left:derives G(SignedFamily.selected e t a))(right:derives G(SignedFamily.selected e t b))
 (bound:derives G(Le(erased a)B))(same:derives G(Eq(full a)(full b))):
 derives G(answer e(Workspace.price B)(erased a)(erased b)).
Proof.
 pose(L:=erasure _ _ _ _ left);pose(R:=erasure _ _ _ _ right).
 pose(X:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _) same L).
 pose(eq:=ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ joint raw X R).
 exact(move_end _ _ _ _ _ _ (refl_at _ _ _ _ _ resources left bound)eq).
Qed.
Theorem tag8 G e W B t A c (resources:local G e B)
 (joint:derives G(TypingProgram.model(e 3)(e 5)(Succ W)(e 4)))(raw:derives G(model W(e 5)(Succ W)))
 (compare:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a b,SignedFamily.fits J(rn f B)a b->
 derives J(SignedFamily.selected(act(rn f)e)(rn f t)a)->derives J(SignedFamily.selected(act(rn f)e)(rn f t)b)->
 derives J(Eq(full a)(full b))):
 derives G(claim e B(Workspace.price B)(key 8 [e 8;e 9;t;A](label e t t A)[c])t t A).
Proof.
 apply imp_intro,under,SignedFamily.introduce;intros J f mv a b size L R;rewrite price_ren.
 pose proof(mv _ joint)as M;rewrite TypingViews.model_ren in M.
 pose proof(mv _ raw)as O;rewrite model_rename in O.
 exact(at_sites _ _ _ _ _ _ _ (SignedSteps.move _ _ _ _ _ mv resources) M O L R (fst(each _ _ _ _ size))(compare _ _ mv _ _ size L R)).
Qed.
Print Assumptions at_sites.
Print Assumptions tag8.
