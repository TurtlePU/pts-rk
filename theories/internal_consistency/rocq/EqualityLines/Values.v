(** Select all term values needed by one source axiom in a common R context. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From ModelChoice Require Moves.
From ModelQuery Require Import World Syntax.
From HSepAdapter Require Spine Trace Graph.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Definition value w (env:nat->term(dim w)) t x :=
 exists m i,t=Spine.term m i /\ Trace.path w m (env i) x /\ proves w(cap w 0 x).
Definition moved {w j} (f:move w j)(env:nat->term(dim w)) i:=trename(ren f)(env i).
Lemma carry {w j}(f:move w j) env t x : value w env t x ->
 value j (moved f env) t (trename(ren f)x).
Proof. intros [m[i[shape[path fit]]]];exists m,i;repeat split;auto.
 - apply Trace.move,path.
 - apply Graph.cap_move,fit.
Qed.
Definition values w env ts := forall t,In t ts->exists x,value w env t x.
Theorem select ts (wf:Forall (fun t=>Theories.term_wf Theories.TH t=true) ts) :
 forall w env Z,Graph.valid w->(forall i,proves w(cap w 0(env i)))->
 (forall j(f:move w j),values j(moved f env)ts->proves j(frename(ren f)Z))->proves w Z.
Proof.
 induction wf as [|t ts good all ih];intros w env Z law fits use.
 - pose proof(use w (World.id w) ltac:(intros a h;inversion h)) as end0.
   rewrite Moves.form_id in end0 by reflexivity;exact end0.
 - destruct(Spine.classified t good) as [m[i ->]].
   apply(ih w env Z law fits). intros j f chosen.
   apply(Trace.choose m j (moved f env i)(frename(ren f)Z)(Graph.moved f law)(Graph.cap_move f _ (fits i))).
   intros k g x fit path. rewrite fq. apply(use k(comp f g)).
   intros t [eq|inside].
   + subst t;exists x,m,i;split;[reflexivity|split;[|exact fit]].
     unfold moved;rewrite <-sq;exact path.
   + destruct(chosen t inside) as [y [h[a[eq[trace bound]]]]].
     exists(trename(ren g)y),h,a;split;[exact eq|split;[|apply Graph.cap_move,bound]].
     unfold moved;rewrite <-sq;apply Trace.move,trace.
Qed.
Lemma snoc m : forall w a b z,Trace.path w m a b -> proves w(cap w 0 z) ->
 proves w(Graph.image w b z) -> Trace.path w (S m) a z.
Proof.
 induction m;intros w a b z path bound edge.
 - change(a=b) in path;subst;exists z;split;[exact bound|split;[exact edge|reflexivity]].
 - destruct path as [u [fit [first tail]]]. exists u;split;[exact fit|split;[exact first|]].
   apply(IHm w u b z tail bound edge).
Qed.
Lemma successor w env t a z : value w env t a -> proves w(cap w 0 z)->
 proves w(Graph.image w a z)->value w env (Theories.vh t) z.
Proof. intros [m[i[-> [path _]]]] fit edge;exists (S m),i;split;[reflexivity|split;[apply (snoc m w _ _ _ path fit edge)|exact fit]]. Qed.
Print Assumptions select.
Print Assumptions successor.
