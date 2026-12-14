(** Pay both heights from the same physical declaration slot. *)
From Stdlib Require Import List Lia.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupPublish Require Publish.
From ManuscriptLookupPrice Require Schedule AtLookup.
From ManuscriptLookupExtension Require Receiver.
From ManuscriptWeakHorizon Require Horizon.
From ManuscriptStandaloneWeak Require Input Site Lookup.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptFormationGraph Require MeasuredGraft GraftBudget RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row q R:=(fact R(Succ q)).
Local Abbreviation raw q R:=(model q R(Succ q)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition parent (a:env) c:=RuleGraph.digit RuleGraph.extend a [c].
Definition result z a Y c:=Publish.result z a Y(parent a c).
Lemma parent_ren a c f:rn f(parent a c)=parent(act f a)(rn f c).
Proof.
 unfold parent,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node.
 rewrite !ArithmeticCallSyntax.pair_rename,!ArithmeticTypedSourceApplicationRules.codes_rename.
 unfold RuleGraph.label,RuleGraph.key;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
  ArithmeticCheckerRules.rule_extend make ArithmeticHornProofs.head];reflexivity.
Qed.
Lemma moved z a Y c f:rename_formula f(result z a Y c)=result(rn f z)(act f a)(rn f Y)(rn f c).
Proof. unfold result;rewrite Publish.moved,parent_ren;reflexivity. Qed.

Lemma height G a c h b (d:b 8=c)(k:b 12=h)(paid:le G h c):le G(Site.height b)(parent a c).
Proof.
 eapply(Horizon.parent G (RuleGraph.label RuleGraph.extend a)(RuleGraph.key RuleGraph.extend a)
  [c] 0 0 c c b _ eq_refl eq_refl).
 - rewrite d;apply reflexive.
 - rewrite k;exact paid.
 - apply eq_reflexivity.
Qed.

Lemma move_frame G J f q R H a c (m:mv G J f)
 (site:Physical.frame G q R(Workspace.price q)H a c):
 Physical.frame J(rn f q)(rn f R)(Workspace.price(rn f q))(rn f H)(act f a)(rn f c).
Proof.
 pose(F:=Input.move _ _ _ _ _ _ _ _ m (Physical.newest _ _ _ _ _ _ _ site)).
 constructor;[exact(Input.guards F)|exact(Input.declaration F)|].
 pose proof(Input.charged F)as h;unfold Workspace.price in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
Qed.

Theorem newest G q R H a c Y z (dst:derives G(raw q R))(dim:derives G(Depth.model(Workspace.price q)H))
 (site:Physical.frame G q R(Workspace.price q)H a c)
 (look:derives G(row q R Lookup[ext(a 1)(a 4);Zero;Y]))(fee:le G(it Schedule.levels q)z):
 derives G(result z a Y c).
Proof.
 pose(b:=Physical.layout a c(a 4)(U(a 5))c c).
 pose(D:=Input.Source G q R(Workspace.price q)H(Lookup.at_sort b(a 4)(a 5))(Physical.extension site)
  (Physical.tree site)(Physical.height site)(Physical.tree site)(Physical.height site)).
 exact(AtLookup.newest G q R H b Y(a 5)(parent a c)z dst dim
  (height G a c c b eq_refl eq_refl(reflexive _ _))fee D look).
Qed.

Theorem older G q R H a c j X Y z (dst:derives G(raw q R))(dim:derives G(Depth.model(Workspace.price q)H))
 (site:Physical.frame G q R(Workspace.price q)H a c)
 (tail:derives G(row q R Lookup[a 1;j;X]))
 (look:derives G(row q R Lookup[ext(a 1)(a 4);Succ j;Y]))
 (fee:le G(it Schedule.levels q)z)(old:derives G(Reserve.typed q(a 0)(a 1)X c)):
 derives G(result z a Y c).
Proof.
 eapply(Receiver.packet _ _ _ _ _ _ _ _ _ dst dim old);intros J f m g p h tree dep paid.
 rewrite moved. pose(a':=act f a). pose(c':=rn f c). pose(q':=rn f q).
 pose(b:=Physical.layout a' c'(rn f X)(U g)p h).
 pose(F:=move_frame _ _ _ _ _ _ _ _ m site).
 pose(D:=Input.Source J q' (rn f R)(Workspace.price q')(rn f H)(Lookup.at_sort b(rn f X)g)
  (Physical.extension F)(Physical.tree F)(Physical.height F)tree dep).
 pose proof(m _ look)as lk;pose proof(m _ tail)as tl;rewrite fact_rename in lk,tl;
 cbn [map rename_term]in lk,tl;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ dst)as src;rewrite model_rename in src.
 pose proof(m _ dim)as md;rewrite Depth.model_ren in md;unfold Workspace.price in md;rewrite ArithmeticTermTowerBounds.iterate_rename in md.
 pose proof(m _ fee)as bill;cbn[rename_formula]in bill;rewrite ArithmeticTermTowerBounds.iterate_rename in bill.
 exact(AtLookup.older J q' _ _ b(rn f Y)g(parent a' c')(rn f z)src md
  (height J a' c' h b eq_refl eq_refl paid)bill (rn f j)(rn f X)D tl lk).
Qed.
Print Assumptions newest.
Print Assumptions older.
