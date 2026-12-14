(** Decode one of the literal outer lifts in a finite H model. Under the
    four equality binders substitution is actual equality of elements. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidScopedSemantics
 HOrdinalGraphs HSetoidFacts HFullNatGraphs HNativeFullNatSyntax.
From AppendixA Require FiniteModel.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Addition.
Import ListNotations.
Unset Implicit Arguments.
Module F:=FiniteModel.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation sat := (hs_formula_denote M).
Lemma recursive_two rho p (sp:scoped 2 p=true):
 sat rho(hns_rec_apply2 p (Var 1)(Var 0)) <-> hs_template_denote M[rho 1;rho 0]p.
Proof.
 change ((forall i, i=rho 1 -> forall j,j=i -> forall l,l=rho 0 ->
   forall u,u=l -> sat(hs_extend M u(hs_extend M l(hs_extend M j(hs_extend M i rho))))
        (h_instance p [Var 2;Var 0])) <-> hs_template_denote M[rho 1;rho 0]p).
 split.
 - intro f;specialize(f _ eq_refl _ eq_refl _ eq_refl _ eq_refl).
   exact(proj1(hs_instance_slots_denote M _ p [Var 2;Var 0] sp)f).
 - intros h i -> j -> l -> u ->;apply(proj2(hs_instance_slots_denote M _ p [Var 2;Var 0] sp));exact h.
Qed.
Lemma natural rho a: sat rho(hns_nat a) <-> hss_nat M(hs_term_denote M rho a).
Proof. unfold hns_nat;rewrite hss_instantiate1_denote,Ordinals.nat_form;reflexivity. Qed.

Local Opaque h_full_nat_add_formula h_full_nat_one_formula successor empty hns_rec_apply3 hns_rec_apply2.
Lemma product s a b c:
 hs_template_denote M[a;b;c](hns_mul_stage_template(S s)) <->
 hns_mul_lift M (fun x y z=>hs_template_denote M[x;y;z](hns_mul_stage_template s)) a b c.
Proof.
 unfold hs_template_denote at 1;cbn [hns_mul_stage_template].
 unfold hns_mul_lift_template,hns_mul_lift.
 do 3 (rewrite F.den_and;apply hns_and_iff;[apply natural|]).
 rewrite F.den_or;apply hns_or_iff.
 - rewrite F.den_and;apply hns_and_iff;[apply hss_empty_denote|].
   rewrite F.den_or;apply hns_or_iff;apply hss_empty_denote.
 - rewrite F.den_and;apply hns_and_iff;[rewrite hss_denote_not,hss_empty_denote;reflexivity|].
   rewrite F.den_ex;apply hns_ex_iff;intro i.
   rewrite F.den_ex;apply hns_ex_iff;intro r.
   rewrite F.den_and;apply hns_and_iff;[apply Ordinals.successor|].
   rewrite F.den_and;apply hns_and_iff;[apply hfg_add_formula_denote|].
   exact(Addition.recursive_row k _ _ (hns_mul_stage_scoped s)).
Qed.
Lemma power s a c:
 hs_template_denote M[a;c](hns_exp_stage_template(S s)) <->
 hns_exp_lift M (fun x z=>hs_template_denote M[x;z](hns_exp_stage_template s)) a c.
Proof.
 unfold hs_template_denote at 1;cbn [hns_exp_stage_template].
 unfold hns_exp_lift_template,hns_exp_lift.
 do 2 (rewrite F.den_and;apply hns_and_iff;[apply natural|]).
 rewrite F.den_or;apply hns_or_iff.
 - rewrite F.den_and;apply hns_and_iff;[apply hss_empty_denote|apply hfg_one_formula_denote].
 - rewrite F.den_ex;apply hns_ex_iff;intro i.
   rewrite F.den_ex;apply hns_ex_iff;intro r.
   rewrite F.den_and;apply hns_and_iff;[apply Ordinals.successor|].
   rewrite F.den_and;apply hns_and_iff;[apply hfg_add_formula_denote|].
   exact(recursive_two _ _ (hns_exp_stage_scoped s)).
Qed.
End Level.
Print Assumptions product.
Print Assumptions power.
