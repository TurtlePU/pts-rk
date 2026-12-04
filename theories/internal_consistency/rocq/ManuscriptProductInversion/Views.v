From Stdlib Require Import List.
From ManuscriptProductInversion Require Parent SideView.
From ManuscriptProductShapes Require Shape.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptMeasuredBinder Require Bank Projection Select.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptFormationOperator Require Side.
From ManuscriptBinderSources Require Fields.
From ManuscriptChangedDomain Require Guards.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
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
Local Abbreviation reg:=Projection.product.
Definition rows z a cap:=And(Side.saved z(Parent.dom a)cap)(Side.saved z(Parent.fam a)cap).
Lemma rows_ren z a cap f:rename_formula f(rows z a cap)=rows(rn f z)(act f a)(rn f cap).
Proof. unfold rows;cbn [rename_formula];rewrite !Side.moved,Parent.dom_ren,Parent.fam_ren;reflexivity. Qed.

Lemma compose G (e:env) f g tags d D s x
 (o:Agreement.occurrence G(act g(act f e))tags d D s x):
 Agreement.occurrence G(act(fun i=>g(f i))e)tags d D s x.
Proof.
 destruct o as [p T l h tr tag dm cap].
 refine(Agreement.Occurrence _ _ _ _ _ _ _ p T l h _ _ _ _).
 all:unfold act in *;repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in *;assumption.
Qed.

Theorem both G e a z cap X Y Z (w:Fold.world G e)(zq:le G(Bank.width z)(t e 0))(old:le G(e 0)z)
 (pay:le G(Succ cap)z)(clock:le G(Succ cap)(t e 8))(gd:derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.product_eq a))
 (l:derives G(rows z(reg false a)cap))(r:derives G(rows z(reg true a)cap))
 (L:occ G e(a 0)(a 1)(pi(a 4)(a 6))X)(R:occ G e(a 0)(a 1)(pi(a 5)(a 7))Y)
 (use:Shape.use G e a X Y Z):derives G Z.
Proof.
 pose(dn:=ManuscriptChangedDomain.Guards.depth _ _ _ _ (Fields.product_source _ _ _ _ gd)).
 eapply(SideView.from_saved G e(reg false a)z cap X Z w zq old pay clock (Projection.fit _ _ _ false _ gd)
  (Projection.guards _ _ _ false _ gd)dn(and_left _ _ _ l)(and_right _ _ _ l)L).
 intros J f mf A B left.
 pose proof(mf _ gd)as gd';rewrite Generic.guards in gd'.
 pose proof(mf _ dn)as num;rewrite fact_rename in num.
 pose proof(mf _ zq)as width;cbn [rename_formula]in width;rewrite Bank.width_ren in width.
 pose proof(mf _ r)as rows';rewrite rows_ren in rows'.
 pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ mf R)as ind;rewrite ArithmeticBinaryConstructors.binary_rename in ind.
 eapply(SideView.from_saved J(act f e)(reg true(act f a))(rn f z)(rn f cap)(rn f Y)_ (Fold.move _ _ _ _ mf w)
   width(mf _ old)(mf _ pay)(mf _ clock)(Projection.fit _ _ _ true _ gd')(Projection.guards _ _ _ true _ gd')
   num(and_left _ _ _ rows')(and_right _ _ _ rows')ind).
 intros I g mg C D right. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 destruct left as [ld lb lx],right as [rd rb ry].
 pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ mg ld)as ld'.
 pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ mg lb)as lb'.
 pose proof(mg _ lx)as lx';cbn [rename_formula]in lx';rewrite AgreementProductView.product_ren in lx'.
 set(fg:=fun i=>g(f i)). apply(use I fg (Select.join _ _ _ _ _ mf mg)).
 refine(Shape.Parts _ _ _ _ _ (rn g A) C (rn g B) D _ _ _ _ _ _).
 all: unfold fg, Parent.subj, reg, Projection.product, Projection.choose, act, Query.trace in *.
 all: cbn [nth] in *.
 all: repeat rewrite ArithmeticBinaryConstructors.binary_rename in lb'.
 all: repeat rewrite ArithmeticBinaryConstructors.binary_rename in rb.
 all: repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in *.
 all: try assumption.
 all: eapply (compose I (Query.trace e) f g); assumption.
Qed.
Print Assumptions both.
