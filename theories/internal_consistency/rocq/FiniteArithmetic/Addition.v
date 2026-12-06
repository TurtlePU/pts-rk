(** The five native top-rank lifts compute exactly the first five columns,
    at every diagram level. The interior relation is left arbitrary. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidFacts
 HOrdinalGraphs HSetoidScopedSemantics HNativeFullNatSyntax HFullNatGraphs.
From AppendixA Require FiniteModel FiniteCodes.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable ZeroGraphs.
Module F:=FiniteModel.
Import ListNotations.
Unset Implicit Arguments.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation sat := (hs_formula_denote M).
Lemma recursive_row rho p (scope:scoped 3 p=true) :
 sat rho(hns_rec_apply3 p (Var 2)(Var 1)(Var 0)) <->
 hs_template_denote M [rho 2;rho 1;rho 0] p.
Proof.
 change ((forall i, i=rho 1 -> forall j, j=i -> forall l, l=rho 0 ->
   forall u, u=l -> sat (hs_extend M u (hs_extend M l (hs_extend M j (hs_extend M i rho))))
        (h_instance p [Var 6;Var 2;Var 0])) <-> hs_template_denote M [rho 2;rho 1;rho 0] p).
 split.
 - intro f;specialize(f _ eq_refl _ eq_refl _ eq_refl _ eq_refl).
   apply (proj1(hs_instance_slots_denote M _ p [Var 6;Var 2;Var 0] scope) f).
 - intros h i -> j -> l -> u ->;apply(proj2(hs_instance_slots_denote M _ p [Var 6;Var 2;Var 0] scope));exact h.
Qed.
Lemma layer rho p (sp:scoped 3 p=true):
 sat rho(hns_add_lift_template p) <->
 hns_add_lift M (fun a b c=>hs_template_denote M[a;b;c]p) (rho 0)(rho 1)(rho 2).
Proof.
 unfold hns_add_lift_template,hns_add_lift.
 assert(nat_row:forall a,sat rho(hns_nat a)<->hss_nat M(hs_term_denote M rho a)) by
  (intro a;unfold hns_nat;rewrite hss_instantiate1_denote,Ordinals.nat_form;reflexivity).
 rewrite !F.den_and,!nat_row,F.den_or,F.den_and.
 repeat setoid_rewrite F.den_ex;repeat setoid_rewrite F.den_and.
 setoid_rewrite (recursive_row _ p sp).
 repeat setoid_rewrite Ordinals.successor.
 rewrite hss_empty_denote,hss_denote_eq;reflexivity.
Qed.
Lemma predecessor a c z (name:Atoms.names k c z)(fit:z<=k)(succ:hss_successor M a c) :
 exists i,z=S i /\ Atoms.names k a i.
Proof.
 pose proof(hss_successor_member M (F.base_model k) a c succ)as mem.
 change(FiniteCodes.member (F.val k a)(F.val k c))in mem.
 rewrite name,Ordinals.below in mem;destruct mem as [i [_ ni]].
 exists i;split;[symmetry;exact(proj1(ZeroGraphs.successor_names k a c i z ni name fit)succ)|exact ni].
Qed.
Theorem columns steps : forall x y z a b c, y<steps -> x<=k -> y<=k -> z<=k ->
 Atoms.names k a x -> Atoms.names k b y -> Atoms.names k c z ->
 (hs_template_denote M [a;b;c](hns_add_stage_template steps)<-> x+y=z).
Proof.
 induction steps as [|s ih];intros x y z a b c small hx hy hz na nb nc;[lia|].
 unfold hs_template_denote;cbn [hns_add_stage_template];rewrite layer by apply hns_add_stage_scoped.
 change(hns_add_lift M (fun l r v=>hs_template_denote M[l;r;v](hns_add_stage_template s)) a b c <-> x+y=z).
 unfold hns_add_lift;split.
 - intros [_ [_ [_ [[empty eq]|[i [j [si [sj prev]]]]]]]].
   + apply(ZeroGraphs.empty_named k b y nb)in empty.
     change(c=a)in eq;apply(Atoms.eq_names k c a z x nc na)in eq;lia.
   + destruct(predecessor _ _ _ nb hy si)as [u [uy nu]].
     destruct(predecessor _ _ _ nc hz sj)as [v [vz nv]].
     apply(proj1(ih x u v a i j ltac:(lia) hx ltac:(lia) ltac:(lia) na nu nv))in prev;lia.
 - intro sum;split;[exact(Ordinals.nat_value k a x hx na)|].
   split;[exact(Ordinals.nat_value k b y hy nb)|].
   split;[exact(Ordinals.nat_value k c z hz nc)|].
   destruct y as [|y].
   + left;split;[apply(proj2(ZeroGraphs.empty_named k b 0 nb));reflexivity|
     apply(proj2(Atoms.eq_names k c a z x nc na));lia].
   + destruct z as [|z];[lia|right].
     pose(i:=GraphTable.slot k y);pose(j:=GraphTable.slot k z).
     assert(ni:Atoms.names k i y)by(apply GraphTable.named;lia).
     assert(nj:Atoms.names k j z)by(apply GraphTable.named;lia).
     exists i,j;split;[apply(proj2(ZeroGraphs.successor_names k i b y (S y) ni nb hy));reflexivity|].
     split;[apply(proj2(ZeroGraphs.successor_names k j c z (S z) nj nc hz));reflexivity|].
     apply(proj2(ih x y z a i j ltac:(lia) hx ltac:(lia) ltac:(lia) na ni nj));lia.
Qed.
Theorem first_five x y z (small:y<5)(hx:x<=k)(hy:y<=k)(hz:z<=k) :
 hs_template_denote M [GraphTable.slot k x;GraphTable.slot k y;GraphTable.slot k z] h_full_nat_add_template
 <-> x+y=z.
Proof. rewrite hns_add_exact_syntax;apply columns;auto using GraphTable.named. Qed.
End Level.
Print Assumptions layer.
Print Assumptions first_five.
