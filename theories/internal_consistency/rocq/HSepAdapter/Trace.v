(** A chosen finite chain of actual, bounded hierarchy edges, stable under
    every change of proof context used to open a table witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelQuery Require Import World Syntax.
From HSepAdapter Require Graph.
Import ListNotations FirstOrder FunctionalSyntax.

Fixpoint path w m (a b:term(dim w)):Prop := match m with
 | 0=>a=b | S h=>exists y,proves w(cap w 0 y) /\ proves w(Graph.image w a y) /\ path w h y b end.
Lemma move m : forall w j(f:World.move w j)a b,path w m a b ->
 path j m(trename(ren f)a)(trename(ren f)b).
Proof.
 induction m;intros w j f a b data;cbn [path] in *;[congruence|].
 destruct data as [y[small[edge tail]]];exists(trename(ren f)y);split;[apply Graph.cap_move,small|].
 split;[apply Graph.image_move,edge|apply IHm,tail].
Qed.
Theorem choose m : forall w a Z,Graph.valid w->proves w(cap w 0 a)->
 (forall j(f:World.move w j)b,proves j(cap j 0 b)->path j m (trename(ren f)a)b->
   proves j(frename(ren f)Z))->proves w Z.
Proof.
 induction m;intros w a Z laws fit use.
 - pose(f:=World.id w);pose proof(use w f (trename(ren f)a) (Graph.cap_move f _ fit) eq_refl)as h.
   unfold f in h;rewrite ModelChoice.Moves.form_id in h by reflexivity;exact h.
 - eapply Graph.choose;[exact laws|exact fit|]. intros j f y small hit.
   apply (IHm j y (frename(ren f)Z) (Graph.moved f laws) small).
   intros k g b ok chain. rewrite fq.
   apply(use k(comp f g)b ok);exists(trename(ren g)y);split;[apply Graph.cap_move,small|].
   split;[rewrite <-sq;apply Graph.image_move,hit|exact chain].
Qed.
Print Assumptions choose.
