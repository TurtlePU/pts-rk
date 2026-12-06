(** Compactness as finite support of a proof with one named parameter tuple.
    No model is selected from a sequence of finite countermodels. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Theories Hilbert HSetoidSemantics FOLBridgeSyntax HilbertCompleteness
 HModelCompactness.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require NamedSemantics RelativeFOL RelativeRecovery RelativeR.
Import ListNotations.
Unset Implicit Arguments.
Module N:=NamedSemantics.
#[local] Existing Instance hmc_functions.
#[local] Existing Instance h_fol_predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Inductive base:hmc_formula->Prop:=
| law label p:axiom_formula TH label=Some p ->base(hmc_close(hmc_encode p))
| stability flag:base(hmc_close(N.saturation flag)).
Definition theory (s:nat->HSyntax.formula) q:=base q \/ exists n,q=hmc_name_free(s n).
Lemma theory_closed s:Theories.closed_T(theory s).
Proof. intros q [standard|[i ->]];[destruct standard;apply Bounded.close_closed|apply hmc_named_closed]. Qed.

Definition consequence (s:nat->HSyntax.formula) p:=
 forall B M rho,RelativeRecovery.laws B M ->
 (forall i,RelativeRecovery.interpret B M rho(s i))->RelativeRecovery.interpret B M rho p.
Lemma derive s p (wf:formula_wf TH p=true)(wfs:forall n,formula_wf TH(s n)=true)
 (valid:consequence s p):
 @FragmentND.tprv hmc_functions h_fol_predicates Core.falsity_on Core.class(theory s)(hmc_name_free p).
Proof.
 apply(@semi_completeness_exploding hmc_functions h_fol_predicates hmc_function_dec h_fol_predicate_dec
 hmc_enumerator hmc_enumerator_correct EnumerabilityFacts.bool_enum EnumerabilityFacts.enumerator__T_bool
 (theory s)(hmc_name_free p));[apply theory_closed|apply hmc_named_closed|].
 intros D I B rho expl accepts.
 pose(eqv:=N.atom D I true);pose(mem:=N.atom D I false).
 pose(M:=N.model D I (rho 0) eqv mem).
 assert(cmp:N.compares D I B eqv mem).
 { intros flag x y;split;[destruct flag;apply RelativeR.unit|].
   pose proof(N.close D I B (N.saturation flag) rho rho
     (accepts _ (or_introl(stability flag))))as dn.
   destruct flag;exact(dn x y). }
 apply(proj2(N.named D I B (rho 0) eqv mem cmp p rho wf)).
 apply(valid B M (hmc_constant_valuation I)).
 - intros label a ax v;apply(proj1(N.read D I B (rho 0) eqv mem cmp a
     (@accepted_axiom_language TH _ _ ax)v)).
   eapply N.close;apply accepts;left;exact(law label a ax).
 - intro n;apply(proj1(N.named D I B (rho 0) eqv mem cmp (s n) rho (wfs n))).
   apply accepts;right;exists n;reflexivity.
Qed.

Lemma support s l:(forall q,List.In q l->theory s q)->
 exists n,forall q,List.In q l->base q \/ exists i,i<=n /\ q=hmc_name_free(s i).
Proof.
 induction l as [|a l ih];intro covered.
 - exists 0;intros q [].
 - destruct(ih(fun q member=>covered q(or_intror member)))as [n tail].
   destruct(covered a(or_introl eq_refl))as [ax|[i ->]].
   + exists n;intros q [<-|inside];[now left|apply tail,inside].
   + exists(Nat.max n i);intros q [<-|inside].
     * right;exists i;split;[lia|reflexivity].
     * destruct(tail q inside)as [ax|[j [le eq]]];[now left|right;exists j;split;auto;lia].
Qed.
Definition lifted B M (v:hs_valuation M):@FragmentCore.interp hmc_functions h_fol_predicates (hs_carrier M):=
 {| FragmentCore.i_func:=@FragmentCore.i_func _ _ _ (hmc_extend M v);
    FragmentCore.i_atom:=fun b args=>RelativeR.J B(@FragmentCore.i_atom _ _ _ (hmc_extend M v)b args)|}.
Lemma lifted_model B M v:
 N.model (hs_carrier M)(lifted B M v)(hs_default M)(hs_equality M)(hs_membership M)=M.
Proof. destruct M;reflexivity. Qed.

Lemma lifted_open B M v env a (wf:formula_wf TH a=true):
 N.truth _ (lifted B M v) B env(hmc_encode a) <-> RelativeRecovery.interpret B M env a.
Proof.
 pose proof(N.read _ (lifted B M v) B (hs_default M)(hs_equality M)(hs_membership M)
   ltac:(intros [|] x y;reflexivity) a wf env)as agree;destruct M;exact agree.
Qed.
Lemma lifted_named B M v env a (wf:formula_wf TH a=true):
 N.truth _ (lifted B M v) B env(hmc_name_free a) <-> RelativeRecovery.interpret B M v a.
Proof.
 pose proof(N.named _ (lifted B M v) B (hs_default M)(hs_equality M)(hs_membership M)
   ltac:(intros [|] x y;reflexivity) a env wf)as agree;destruct M;exact agree.
Qed.
Theorem compact s p (wfs:forall n,formula_wf TH(s n)=true)(wf:formula_wf TH p=true)
 (valid:consequence s p):
 exists n,forall B M rho,RelativeRecovery.laws B M ->
 (forall i,i<=n->RelativeRecovery.interpret B M rho(s i))->RelativeRecovery.interpret B M rho p.
Proof.
 destruct(derive s p wf wfs valid)as [l [cov finite]];destruct(support s l cov)as [n bound].
 exists n;intros B M v laws first.
 pose(I:=lifted B M v);pose(rho:=fun _:nat=>hs_default M).
 assert(stable:RelativeFOL.stable (hs_carrier M) I B)
   by (apply RelativeFOL.atom_stable;intros r args h denied;apply h;intro evidence;exact(evidence denied)).
 apply(proj1(lifted_named B M v rho p wf));apply(RelativeFOL.sound _ I B stable _ _ finite);intros q member.
 destruct(bound q member)as [ax|[i [le ->]]].
 - destruct ax as [label a ax|b];apply N.close_intro;intro env.
   + apply(proj2(lifted_open B M v env a (@accepted_axiom_language TH _ _ ax))),(laws label a ax).
   + intros x y h denied;apply h;intro evidence;exact(evidence denied).
 - apply(proj2(lifted_named B M v rho (s i)(wfs i))),first,le.
Qed.
Print Assumptions derive.
Print Assumptions compact.
