(** A positive total selects the literal body or children instruction,
    without fixing the contribution from either child or the root. *)
From Stdlib Require Import List.
From ManuscriptPositiveRouting Require Import Settings Recursion.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticPass Require DegreeProgram PassRows PassFunction LinkFunction.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Local Ltac split_pass M P pos:=
 eapply(PassRows.inspect _ _ _ _ _ Tree _ _ (phy_pass _ _ M) P);intros ins ok op J f a m E guard rec orig;
 destruct(PassFunction.dormant ins)eqn:dorm;
 [destruct(PassFunction.dormant_shape ins a dorm)as [_ [_ zero]];pose proof(E 5)as count;rewrite zero in count;
 apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[apply symmetry;exact count|exact(m _ pos)]]|
 destruct(PassFunction.active_kind ins op dorm)as [->| ->];
 pose proof(E 1)as s;pose proof(E 2)as h0;cbn [DegreeProgram.project DegreeProgram.pass_args nth]in s,h0;
 unfold ap,lam in s,h0;rewrite ArithmeticBinaryConstructors.binary_rename in s,h0].
Lemma lambda G e A b tag h x y c Z(M:derives G(models e))(P:derives G(pass e(lam A b)(lam tag h)x y c))(pos:derives G(Le(Succ Zero)c))
 (use:forall J f,moves G J f->forall t l j,
 derives J(pass(act f e)(rn f b)(rn f h)t l j)->
 derives J(Eq(lam(rn f A)t)(rn f x))->derives J(Eq(lam(rn f tag)l)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 split_pass M P pos.
 - apply(use _ _ m (a 5)(a 6)(a 7)).
   + exact(PassFunction.change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ s)
       (ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ h0)(rec 0 _ _ eq_refl)).
   + eapply transitivity;[|exact(E 3)];apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact(ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ s)|apply eq_reflexivity].
   + eapply transitivity;[|exact(E 4)];apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact(ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ h0)|apply eq_reflexivity].
 - apply false_elim;exact(LinkFunction.different J DegreeProgram.app DegreeProgram.lambda _ _ _ _ ltac:(discriminate) s).
Qed.
Lemma application G e b u l h x y c Z(M:derives G(models e))(P:derives G(pass e(ap b u)(ap l h)x y c))(pos:derives G(Le(Succ Zero)c))
 (use:forall J f,moves G J f->forall F L U N cf cu flag,
 derives J(pass(act f e)(rn f b)(rn f l)F L cf)->derives J(pass(act f e)(rn f u)(rn f h)U N cu)->
 derives J(link(act f e)F L U N(rn f x)(rn f y)flag)->derives J(rename_formula f Z)):derives G Z.
Proof.
 split_pass M P pos.
 - apply false_elim;exact(LinkFunction.different J DegreeProgram.lambda DegreeProgram.app _ _ _ _ ltac:(discriminate) s).
 - apply(use _ _ m(a 5)(a 6)(a 8)(a 9)(a 7)(a 10)(a 13)).
   + exact(PassFunction.change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ s)
       (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ h0)(rec 0 _ _ eq_refl)).
   + exact(PassFunction.change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ s)
       (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ h0)(rec 1 _ _ eq_refl)).
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 5;a 6;a 8;a 9;a 11;a 12;a 13]);[|exact(rec 2 _ _ eq_refl)].
     exact(E 0,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(E 3,(E 4,(eq_reflexivity _ _,tt)))))))).
Qed.
