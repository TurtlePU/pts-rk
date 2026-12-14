From Stdlib Require Import List.
From ManuscriptProductInversion Require Leaf Parent.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptMeasuredBinder Require Node Projection Bank Select.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptFormationOperator Require Side.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From AgreementIntegration Require AgreementProductView.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace. Local Abbreviation le G n m:=(derives G(Le n m)). Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort). Local Abbreviation ext:=(binary GExtend). Local Abbreviation pi:=(binary TPi).
Local Abbreviation occ G e d D s x:=(Agreement.occurrence G(t e)(e 2)d D s x).
Definition use G e a X Z:=forall J f,mv G J f->forall A B,Parent.view J(act f e)(act f a)(rn f X)A B->derives J(rename_formula f Z).

Theorem from_saved G e a z cap X Z (w:Fold.world G e)(zq:le G(Bank.width z)(t e 0))(old:le G(e 0)z)
 (pay:le G(Succ cap)z)(clock:le G(Succ cap)(t e 8))(small:Workspace.small G a(e 0))
 (guard:derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.product a))(dn:derives G(fact(e 1)(Succ(e 0))Natural[a 0;a 2]))
 (dom:derives G(Side.saved z(Parent.dom a)cap))(fam:derives G(Side.saved z(Parent.fam a)cap))
 (ind:occ G e(a 0)(a 1)(Parent.subj a)X)(go:use G e a X Z):derives G Z.
Proof.
 eapply(Leaf.both _ _ _ _ _ _ _ _ _ _ _ _ _ w(transitive _ _ _ _ (Node.low G z)zq)dom fam).
 intros J f m p h A l q k B marks left right.
 change(derives J(Leaf.row(act f e)(rn f(Parent.dom a))(rn f z)(rn f cap)p h A l))in left.
 change(derives J(Leaf.row(act f e)(rn f(Parent.fam a))(rn f z)(rn f cap)q k B marks))in right.
 rewrite Parent.dom_ren in left;rewrite Parent.fam_ren in right.
 pose proof(m _ guard)as gd;rewrite Generic.guards in gd.
 pose proof(m _ dn)as num;rewrite fact_rename in num.
 pose proof(m _ zq)as width;cbn [rename_formula]in width;rewrite Bank.width_ren in width.
 pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m ind)as ret;unfold Parent.subj in ret;rewrite ArithmeticBinaryConstructors.binary_rename in ret.
 exact(go J f m A B(Parent.write _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fold.move _ _ _ _ m w) width(m _ old)(m _ pay)(m _ clock)
   (fun i=>m _ (small i))gd num left right ret)).
Qed.
