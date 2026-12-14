From Stdlib Require Import List.
From ManuscriptMeasuredBinder Require Select.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require TagInduction TagPackets Storage SubjectTags.
From ManuscriptArithmeticElaboration Require LeafOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax ArithmeticEquality ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition row (e:env) j z cap p h x l:=And(fact(t e 1)(Succ(t e 0))Tree[p;j])
 (And(Depth.tree(t e 18)(t e 19)p h)(And(Le p z)(And(Le h cap)(TagPackets.ready_formula(t e 0)(e 2)p x l)))).
Lemma moved e j z cap p h x l f:rename_formula f(row e j z cap p h x l)=
 row(act f e)(rn f j)(rn f z)(rn f cap)(rn f p)(rn f h)(rn f x)(rn f l).
Proof. unfold row,Depth.tree,Depth.row;cbn [rename_formula];rewrite !fact_rename,TagPackets.formula_ren;reflexivity. Qed.
Theorem one G e d D s T z cap Z(w:Fold.world G e)(fit:le G z(t e 0))(old:derives G(Side.saved z(tj d D s T)cap))
 (go:forall J f,mv G J f->forall p h x l,
   derives J(row(act f e)(rn f(tj d D s T))(rn f z)(rn f cap)p h x l)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(trace:=Fold.trace _ _ w). pose(entry:=Agreement.entry _ _ _ trace).
 pose(resources:=and_left _ _ _(and_right _ _ _ entry)).
 assert(inc:le G (Workspace.price(t e 0))(t e 18))by(do 7 eapply and_right;exact entry).
 eapply(Select.one _ _ _ _ _ _ _ _ _ (Resources.original _ _ resources)(Resources.depth _ _ resources)fit
   (transitive _ _ _ _ fit(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _)inc))old).
 intros J f m p h key cost tree dep.
 pose(tr:=Fold.trace _ _ (Fold.move _ _ _ _ m w)).
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ tr)))).
 pose proof tree as typed;rewrite ArithmeticTypedSourceTreeViews.tj_rename in typed.
 eapply(TagPackets.open_packet _ _ _ _ _ (TagInduction.typing _ _ _ _ _ _ _ _ _ raw (Agreement.tagger _ _ _ tr)typed)).
 intros K g mg x l tagged;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ tree)as tree';rewrite fact_rename in tree';cbn [map]in tree'.
 pose proof(mg _ dep)as dep';unfold Depth.tree,Depth.row in dep';rewrite fact_rename in dep'.
 pose proof(mg _ key)as key';pose proof(mg _ cost)as cost';cbn[rename_formula]in key',cost'.
 pose proof (LeafOccurrence.formula_of _ _ _ _ _ _ tagged) as tag.
 change(derives K(TagPackets.ready_formula(rn g(rn f(t e 0)))(rn g(rn f(e 2)))(rn g p)x l))in tag.
 change (derives K(fact(rn g(rn f(t e 1)))(Succ(rn g(rn f(t e 0))))Tree[rn g p;rn g(rn f(tj d D s T))])) in tree'.
 repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in tag.
 repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in tree'.
 repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in key'.
 repeat rewrite (ArithmeticEquality.rename_term_comp _ g f) in cost'.
 change(derives K(Depth.tree(rn g(rn f(t e 18)))(rn g(rn f(t e 19)))(rn g p)(rn g h)))in dep'.
 rewrite !ArithmeticEquality.rename_term_comp in dep'.
 exact(go K _ (Select.join _ _ _ _ _ m mg)(rn g p)(rn g h)x l(and_intro _ _ _ tree'
  (and_intro _ _ _ dep'(and_intro _ _ _ key'(and_intro _ _ _ cost' tag))))).
Qed.

Lemma row_comp G f g e j z c p h x l (seen:derives G(row(act g(act f e))(rn g(rn f j))(rn g(rn f z))(rn g(rn f c))p h x l)):
 derives G(row(act(fun i=>g(f i))e)(rn(fun i=>g(f i))j)(rn(fun i=>g(f i))z)(rn(fun i=>g(f i))c)p h x l).
Proof. unfold row,t,act in *;cbv beta in seen|-*;rewrite !ArithmeticEquality.rename_term_comp in seen;exact seen. Qed.

Theorem both G e d D s T d' D' s' T' z cap Z(w:Fold.world G e)(fit:le G z(t e 0))
 (L:derives G(Side.saved z(tj d D s T)cap))(R:derives G(Side.saved z(tj d' D' s' T')cap))
 (go:forall J f,mv G J f->forall p h x l q k y m,
    derives J(row(act f e)(rn f(tj d D s T))(rn f z)(rn f cap)p h x l)->
    derives J(row(act f e)(rn f(tj d' D' s' T'))(rn f z)(rn f cap)q k y m)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(one _ _ _ _ _ _ _ _ _ w fit L);intros J f mf p h x l first.
 pose proof(mf _ R)as r;rewrite Side.moved,ArithmeticTypedSourceTreeViews.tj_rename in r.
 eapply(one _ _ _ _ _ _ _ _ _ (Fold.move _ _ _ _ mf w)(mf _ fit)r);intros I g mg q k y m second.
 rewrite <-ArithmeticTypedSourceTreeViews.tj_rename in second.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go I _ (Select.join _ _ _ _ _ mf mg)(rn g p)(rn g h)(rn g x)(rn g l)q k y m).
 - pose proof(mg _ first)as raw;rewrite moved in raw;eapply row_comp;exact raw.
 - eapply row_comp;exact second.
Qed.
