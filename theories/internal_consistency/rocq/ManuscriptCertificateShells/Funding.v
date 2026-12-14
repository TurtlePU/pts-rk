(** A physical recursive field may use one lifted operand. Its new exponent
    allowance fits the very same table and the same incoming tape digit. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticPairSquaring ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Rewrite Physical Double Nested Hit Composition.
Import ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Theorem descend G W B z z' d h left right go_left key F (source:derives G(Le(pair_term left right)(Q h)))
 (inside:derives G(Le key(if go_left:bool then left else right)))(b:derives G(Le B(Q d)))
 (op:derives G(Le z(Q d)))(lift:derives G(Le z'(ArithmeticPairSquaring.square z)))
 (space:derives G(Le(Q(Double.score d h))(it 32 W)))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall h',
   derives J(Le(rn f B)(Q(Succ(rn f d))))->derives J(Le(rn f z')(Q(Succ(rn f d))))->
   derives J(Le(rn f key)(Q h'))->derives J(Le(Q(Double.score(Succ(rn f d))h'))(it 32(rn f W)))->
   derives J(rename_formula f F)):derives G F.
Proof.
 eapply(Nested.peel G h left right F source);intros J f m t height l r.
 apply(use J f m t).
 - eapply transitive;[exact(m _ b)|apply Double.bump with(n:=1)].
 - exact(Nested.square _ _ _ _ (m _ op)(m _ lift)).
 - eapply transitive;[exact(m _ inside)|destruct go_left;assumption].
 - eapply transitive;[apply Double.mono|exact(m _ space)].
   eapply right_equality with(t:=Storage.steps 7(Double.score(Succ(rn f d))t));[|apply Physical.steps_grow].
   eapply transitivity;[apply symmetry,Double.step|].
   unfold Double.score;apply addition_right,multiplication_right,symmetry,height.
Qed.
Lemma hit_space G W B i j A T f u p q (b:derives G(Le B W))(old:derives G(Le(Hit.whole i j A T f u p q)W)):
 derives G(Le(Q(Double.score(Composition.weight B q)(Composition.weight B p)))(it 32 W)).
Proof. eapply transitive;[apply Double.mono;exact(Composition.combine G B i j A T f u p q)|exact(Composition.width _ _ _ _ b old)]. Qed.
Theorem table G v:derives G(BEx(Room.table_bill(Room.six v))(Rewrite.table(shift_term(Room.six v))(Var 0))).
Proof. apply Rewrite.build. Qed.
Print Assumptions descend.
Print Assumptions hit_space.
Print Assumptions table.
