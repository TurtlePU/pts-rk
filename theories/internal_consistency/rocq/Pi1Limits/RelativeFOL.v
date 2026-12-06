(** The local Peirce principle of a stable atomic interpretation suffices
    to replay a finite classical deduction with an arbitrary answer. *)
From Stdlib Require Import Lists.List.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require RelativeR.
Import ListNotations.
Unset Implicit Arguments.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Section Interpretation.
Context {sy:Core.funcs_signature} {pr:Core.preds_signature}.
Local Abbreviation fm:=(@Core.form sy pr Core.FragmentSyntax.frag_operators).
Variable D:Type.
Variable I:@FragmentCore.interp sy pr D.
Variable B:Prop.
Definition truth {ff} rho (p:fm ff):=@FragmentFacts.sat_bot _ _ D I _ B rho p.
Definition eval rho t:=@FragmentCore.eval sy _ D (@FragmentFacts.interp_bot sy pr D B I)rho t.
Lemma subst {ff} rho s (p:fm ff):truth rho(Core.subst_form s p) <-> truth(fun i=>eval rho(s i))p.
Proof. unfold truth,FragmentFacts.sat_bot;rewrite SyntacticOps.falsity_to_pred_subst;apply FragmentFacts.sat_comp. Qed.
Lemma ext {ff} (p:fm ff) rho tau:(forall i,rho i=tau i)->truth rho p <-> truth tau p.
Proof. apply FragmentFacts.sat_ext. Qed.
Definition stable:=forall ff rho (p:fm ff),RelativeR.J B(truth rho p)->truth rho p.
Lemma atom_stable
 (atomic:forall r a, RelativeR.J B(@FragmentCore.i_atom sy pr D I r a)->@FragmentCore.i_atom sy pr D I r a):
 stable.
Proof.
 intros ff rho p;revert rho;induction p as [|ff r terms|ff op p ih q jh|ff op p ih];intro rho.
 - change(RelativeR.J B B->B);unfold RelativeR.J;tauto.
 - apply atomic.
 - destruct op;change(RelativeR.J B(truth rho p->truth rho q)->(truth rho p->truth rho q)).
   intros h hp;apply jh;intros deny;apply h;intro f;apply deny,f,hp.
 - destruct op;intros h x;apply ih;intros deny;apply h;intros all;apply deny,all.
Qed.
Lemma sound (ok:stable) {ff peirce} G p (prf:@FragmentND.prv sy pr ff peirce G p):
 forall rho,(forall q,In q G->truth rho q)->truth rho p.
Proof.
 induction prf;intros rho env.
 - intro hp;apply IHprf;intros q [<-|inside];auto.
 - exact(IHprf1 rho env (IHprf2 rho env)).
 - intro x;apply IHprf;intros q member;apply in_map_iff in member as [a [<- inside]].
   apply(proj2(subst _ _ _));apply(proj2(ext a _ rho ltac:(intros;reflexivity))),env,inside.
 - apply(proj2(subst _ _ _)).
   eapply (proj1(ext phi (Core.scons (eval rho t)rho) (fun i=>eval rho(Core.scons t Core.var i)) ltac:(intros [|i];reflexivity))).
   exact(IHprf rho env (eval rho t)).
 - apply ok;intros _;exact(IHprf rho env).
 - apply env,H.
 - intro h;apply ok;intro deny;apply deny,h;intro yes;apply ok;intros _;apply deny,yes.
Qed.
End Interpretation.
Print Assumptions sound.
