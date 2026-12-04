(** Open and install an arbitrary H value spine, retaining the names that
    were live before its fresh graph witnesses were allocated. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Moves.
From ModelQuery Require Import World Syntax.
From ModelData Require Lookup.
From HSepAdapter Require Named Graph Trace Spine.
Import FirstOrder FunctionalSyntax.
Module C := TableHierarchy.Check.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation v s i := (s(Named.reg i)).
Local Abbreviation t f x := (trename(ren f)x).
Definition keeps {w j} (f:move w j)s k (u:nat->term(dim j)) :=
 forall i,i<k->v u i=t f (v s i).
Lemma keep_set w s k y : forall i,i<k-> v (Named.setname s k (y:term(dim w))) i=v s i.
Proof. intros;apply Named.at_other;lia. Qed.
Lemma unique m : forall w a b x y, Graph.valid w -> proves w(cap w 0 a)->proves w(cap w 0 b)->
 proves w(equal a b) -> Trace.path w m a x -> Trace.path w m b y -> proves w(equal x y).
Proof.
 induction m;intros w a b x y laws ba bb eqn p q.
 - cbn [Trace.path] in p,q;subst;exact eqn.
 - destruct p as [u[bu[au ux]]],q as [z[bz[bz' zy]]].
   refine(IHm w u z x y laws bu bz _ ux zy).
Unshelve.
 eapply Graph.unique;[exact laws|exact bb|exact bu|exact bz| |exact bz'].
 exact(Lookup.move _ true _ _ _ _ _ _ eqn(equality_refl _ _ _)au).
Qed.
Theorem open_path m : forall w s k i K Z,
 i<k -> Named.fields w s -> proves w(cap w 0(v s i)) ->
 proves w(Named.atom s(Spine.path m k i K)) ->
 (forall j(f:move w j)u l a, k<=l->a<l -> Named.fields j u->keeps f s k u->
   proves j(cap j 0(v u a))->Trace.path j m (t f(v s i))(v u a)->
   proves j(Named.atom u(K l a))->proves j(frename(ren f)Z)) -> proves w Z.
Proof.
 induction m;intros w s k i K Z ik fields bound hp use.
 - pose(f:=World.id w);assert(same:forall x:term(dim w),t f x=x)by(intro;apply Moves.term_id;reflexivity).
   assert(keep:keeps f s k s)by(intros j h;symmetry;apply same).
   pose proof(use w f s k i ltac:(lia) ik fields keep bound (same _) hp)as out.
   rewrite Moves.form_id in out by reflexivity;exact out.
 - pose(q:=C.both(C.vh i k)(Spine.path m(S k)k K)).
   apply(Named.open_at w s k q Z fields hp).
   intros j f y byfit data;pose(u:=Named.setname(Named.moved f s)k y).
   pose(fr:=Named.fields_set j _ k y (Named.fields_move f s fields)).
   assert(hy:v u k=y)by apply Named.at_hit.
   assert(old:keeps f s k u)by(intros ii lt;unfold u;rewrite keep_set by exact lt;reflexivity).
   assert(edge:proves j(Graph.image j(t f(v s i)) y)).
   { pose proof(lhs data)as e;change(proves j(Named.atom u(C.vh i k)))in e.
     rewrite (Named.image_at _ _ _ _ fr) in e.
     change(proves j(Graph.image j(v u i)(v u k)))in e;now rewrite (old i ik),hy in e. }
   apply(IHm j u(S k)k K _ ltac:(lia) fr ltac:(now rewrite hy) (rhs data)).
   intros l g u' last a bigger sm fr' hold paid trace next.
   rewrite fq;apply(use l(comp f g)u' last a ltac:(lia) sm fr').
   + intros ii lt;rewrite hold by lia;rewrite old by exact lt;apply sq.
   + exact paid.
   + exists(t g y);split;[apply Graph.cap_move,byfit|]. split;
     [rewrite <-sq;apply Graph.image_move,edge|now rewrite hy in trace].
   + exact next.
Qed.
Theorem write_path m : forall w s k i K b,
 i<k -> Named.fields w s -> Trace.path w m(v s i)b ->
 (forall u l a,k<=l->a<l -> Named.fields w u ->
   (forall j,j<k->v u j=v s j) -> v u a=b -> proves w(Named.atom u(K l a))) ->
 proves w(Named.atom s(Spine.path m k i K)).
Proof.
 induction m;intros w s k i K b ik fr trace use.
 - apply(use s k i);auto;intros;reflexivity.
 - destruct trace as [y[small[edge tail]]].
   apply(Named.put w s k (C.both(C.vh i k)(Spine.path m(S k)k K)) y fr small).
   pose(u:=Named.setname s k y). pose(fr':=Named.fields_set w s k y fr).
   apply conjunction_intro.
   + change(proves w(Named.atom u(C.vh i k)));rewrite(Named.image_at _ _ _ _ fr'),Named.at_hit,Named.at_other by lia;exact edge.
   + apply(IHm w u(S k)k K b ltac:(lia) fr' ltac:(unfold u;rewrite Named.at_hit;exact tail)).
     intros u' l a kl al fr'' same hit;refine(use u' l a ltac:(lia) al fr'' _ hit).
Unshelve.
     intros ii lt;rewrite same by lia;apply Named.at_other;lia.
Qed.
