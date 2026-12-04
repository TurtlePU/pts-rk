From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelData Require Lookup.
From ModelQuery Require Import World Syntax.
From HSepAdapter Require Spine Named Graph Trace.
Import FirstOrder FunctionalSyntax.
Module T := TableHierarchy.Check.
Local Abbreviation r := Named.reg.
Definition column m j i x := Spine.path m j i (fun _ z=>T.mem x z).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mv f a := (trename(ren f)a).
Lemma read m : forall w s j i x a b, i<j -> x<j -> Named.fields w s -> Graph.valid w ->
 proves w(cap w 0 a)->proves w(equal (s(r i)) a)->Trace.path w m a b->
 proves w(Named.atom s(column m j i x))->proves w(Graph.mem w(s(r x)) b).
Proof.
 induction m;intros w s j i x a b ij xj shape laws fit same trace input.
 - cbn [Trace.path] in trace;subst b. change(proves w(Named.atom s(T.mem x i)))in input.
   rewrite (Named.mem_at _ _ _ _ shape) in input.
   exact (Lookup.move _ true _ _ _ _ _ _ (equality_refl _ _ _) same input).
 - destruct trace as [mid[small[edge tail]]]. set(q:=T.both(T.vh i j)(column m (S j) j x)).
   apply(Named.open_at w s j q _ shape input). intros k f y fy data.
   set (v:=Named.setname(Named.moved f s)j y).
   pose proof(Named.fields_set k _ j y (Named.fields_move f s shape))as frame.
   assert(hit:proves k(Graph.image k(mv f (s(r i))) y)).
   { pose proof(lhs data) as raw;change(proves k(Named.atom v(T.vh i j)))in raw.
     rewrite (Named.image_at _ _ _ _ frame) in raw.
     unfold v in raw;rewrite Named.at_hit,Named.at_other in raw by lia;exact raw. }
   pose proof (transport f _ same) as eqn.
   pose proof (Lookup.move _ true _ _ _ _ _ _ eqn(equality_refl _ _ y)hit)as actual.
   pose proof(Graph.unique k (mv f a)y(mv f mid)(Graph.moved f laws)(Graph.cap_move f _ fit)
     fy (Graph.cap_move f _ small) actual (Graph.image_move f _ _ edge)) as align.
   assert(nowfit:proves k(equal(v(r j))(mv f mid))) by (unfold v;rewrite Named.at_hit;exact align).
   pose proof(IHm k v (S j) j x (mv f mid)(mv f b) ltac:(lia) ltac:(lia) frame
    (Graph.moved f laws)(Graph.cap_move f _ small) nowfit (Trace.move m _ _ f _ _ tail)(rhs data))as got.
   unfold v in got;rewrite Named.at_other in got by lia.
   unfold Graph.mem,pred;rewrite Lookup.row_ren,!World.fields;exact got.
Qed.
Lemma write m : forall w s j i x a b,i<j->x<j->Named.fields w s->
 proves w(equal (s(r i))a)->Trace.path w m a b->proves w(Graph.mem w(s(r x))b)->
 proves w(Named.atom s(column m j i x)).
Proof.
 induction m;intros w s j i x a b ij xj frame same trace hit.
 - cbn [Trace.path] in trace;subst b;change(proves w(Named.atom s(T.mem x i))).
   rewrite (Named.mem_at _ _ _ _ frame).
   exact(Lookup.move _ true _ _ _ _ _ _ (equality_refl _ _ _)(eq_sym_rule _ _ _ same) hit).
 - destruct trace as [mid[small[edge tail]]].
   apply(Named.put w s j (T.both(T.vh i j)(column m(S j)j x)) mid frame small).
   set(v:=Named.setname s j mid). pose proof(Named.fields_set w s j mid frame)as new.
   apply conjunction_intro.
   + change(proves w(Named.atom v(T.vh i j)));rewrite (Named.image_at _ _ _ _ new).
     unfold v;rewrite Named.at_hit,Named.at_other by lia.
     exact(Lookup.move _ true _ _ _ _ _ _ (eq_sym_rule _ _ _ same)(equality_refl _ _ _)edge).
   + apply(IHm w v (S j) j x mid b ltac:(lia) ltac:(lia) new).
     * unfold v;rewrite Named.at_hit;apply equality_refl.
     * exact tail.
     * unfold v;rewrite Named.at_other by lia;exact hit.
Qed.
Print Assumptions read.
Print Assumptions write.
