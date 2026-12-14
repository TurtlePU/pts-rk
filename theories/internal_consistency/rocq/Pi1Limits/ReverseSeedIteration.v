(** The multiplication and exponentiation seeds use the same bounded
    iteration, with different initial values and addition arguments. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HInterpretation HSetoidSemantics
 HSetoidFacts HSetoidScopedSemantics HNativeBoundedGraphs HNativeAddition
 HNativeFullNatSyntax HFullNatGraphs HNativeArithmeticSyntax.
From AppendixA Require FiniteModel.
From EqualityPatterns Require Ordinals.
From Pi1Limits Require ReverseFiniteLayers ReverseSeedSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module F:=FiniteModel.
Definition base (power:bool) := if power then hns_exp_base_template else hns_mul_base_template.
Definition next (power:bool) := if power then hns_exp_step_template else hns_mul_step_template.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation rel := (hnb_rel M).
Local Abbreviation sat := (hs_formula_denote M).
Definition initial (power:bool) c := if power then hfg_one M c else hss_empty M c.
Definition other (power:bool)(a r:F.element k) := if power then r else a.
Definition law power d h f := forall a b c,rel f a b c <->
 F.inc k a d /\ F.inc k b d /\ F.inc k c d /\ hss_nat M b /\
 ((hss_empty M b /\ initial power c) \/
 exists i r,hss_successor M i b /\ rel f a i r /\ rel h r (other power a r) c).

Lemma base_slots rho power :
 sat rho(hns_rec_apply2(base power)(Var 2)(Var 0)) <-> initial power (rho 0).
Proof.
 change ((forall i,i=rho 2 -> forall j,j=i -> forall l,l=rho 0 -> forall u,u=l ->
 sat(hs_extend M u(hs_extend M l(hs_extend M j(hs_extend M i rho))))(h_instance(base power)[Var 2;Var 0])) <-> initial power (rho 0)).
 assert(read:forall tau,sat tau(h_instance(base power)[Var 2;Var 0])<->initial power(tau 0)).
 { intro tau;rewrite hs_instance_slots_denote by (destruct power;reflexivity).
   destruct power;cbn [base initial map hs_term_denote];unfold hs_template_denote.
   - unfold hns_exp_base_template;rewrite hfg_one_formula_denote;reflexivity.
   - unfold hns_mul_base_template;rewrite hss_empty_denote;reflexivity. }
 split;[intro h;specialize(h _ eq_refl _ eq_refl _ eq_refl _ eq_refl);apply read in h;exact h|].
 intros made i -> j -> l -> u ->;apply read;exact made.
Qed.
Lemma step_slots rho power :
 sat rho(hns_eval4_fixed(next power)(Var 6)(Var 4)(Var 1)(Var 0)(Var 2)) <->
 rel (rho 6)(rho 0)(other power(rho 4)(rho 0))(rho 2).
Proof.
 unfold hns_eval4_fixed. cbn [ren_term].
 assert(read:forall tau,sat tau(h_instance(next power)[Var 14;Var 6;Var 4;Var 2;Var 0]) <->
    rel (tau 14)(tau 2)(other power(tau 6)(tau 2))(tau 0)).
 { intro tau;rewrite hs_instance_slots_denote by (destruct power;reflexivity).
   destruct power;cbn [next other];unfold hns_exp_step_template,hns_mul_step_template,hs_template_denote.
   all:rewrite ReverseSeedSyntax.hnb_relation_formula_denote;reflexivity. }
 split.
 - intro h;specialize(h _ eq_refl _ eq_refl _ eq_refl _ eq_refl _ eq_refl _ eq_refl _ eq_refl _ eq_refl).
   apply read in h;exact h.
 - intros h i -> j -> l -> u -> v -> w -> x -> y ->;apply read;exact h.
Qed.
Local Opaque Ex And Or Iff h_relation_formula hns_nat hns_eval4_fixed hns_rec_apply2.
Lemma iteration rho power :
 sat rho(hns_iter_rec_template(base power)(next power)) <-> law power(rho 0)(rho 1)(rho 2).
Proof.
 unfold hns_iter_rec_template,law. do 3 (rewrite hss_denote_all;apply ReverseSeedSyntax.each;intro).
 rewrite F.den_iff,ReverseSeedSyntax.hnb_relation_formula_denote,!F.den_and,
 ReverseFiniteLayers.natural,F.den_or,F.den_and,hss_empty_denote,base_slots.

 (* Only the predecessor clause still contains syntax. *)
 setoid_rewrite (F.den_ex k);setoid_rewrite (F.den_ex k);repeat setoid_rewrite (F.den_and k).
 setoid_rewrite (Ordinals.successor k);setoid_rewrite (ReverseSeedSyntax.hnb_relation_formula_denote k);
 setoid_rewrite step_slots;reflexivity.
Qed.
Definition spec power d h f := ReverseSeedSyntax.spec k d h /\ hnb_no_junk M d f /\
 hna_functional M f /\ law power d h f.
Definition window power a b c := exists d,hss_ordinal M d /\ hss_rank_margin M 4 d /\
 exists h f,spec power d h f /\ rel f a b c.
Lemma spec_formula rho (power:bool) d h f :
 sat rho((if power then hns_exp_spec_formula else hns_mul_spec_formula)d h f) <->
 spec power(hs_term_denote M rho d)(hs_term_denote M rho h)(hs_term_denote M rho f).
Proof.
 unfold spec. destruct power;unfold hns_exp_spec_formula,hns_mul_spec_formula;
 rewrite !F.den_and,ReverseSeedSyntax.spec_formula,ReverseSeedSyntax.hnb_no_junk_formula_denote,
 ReverseSeedSyntax.hna_functional_formula_denote;repeat(apply hns_and_iff;[reflexivity|]).
 - rewrite hs_instance_slots_denote by apply hnas_exp_rec_scoped;exact(iteration _ true).
 - rewrite hs_instance_slots_denote by apply hnas_mul_rec_scoped;exact(iteration _ false).
Qed.
Local Opaque hns_exp_spec_formula hns_mul_spec_formula.
Lemma interior rho (power:bool) :
 sat rho(if power then hns_exp_interior_template else hns_mul_interior_template) <->
 window power(rho 0)(if power then rho 0 else rho 1)(if power then rho 1 else rho 2).
Proof.
 destruct power;unfold window,hns_exp_interior_template,hns_mul_interior_template;
 rewrite F.den_ex;apply hns_ex_iff;intro d;rewrite !F.den_and,ReverseSeedSyntax.ord_at,
 ReverseSeedSyntax.margin_at,F.den_ex;do 2 (apply hns_and_iff;[reflexivity|]);
 apply hns_ex_iff;intro h;rewrite F.den_ex;apply hns_ex_iff;intro f;rewrite F.den_and,
 ReverseSeedSyntax.hnb_relation_formula_denote;apply hns_and_iff;try reflexivity.
 - exact(spec_formula _ true _ _ _).
 - exact(spec_formula _ false _ _ _).
Qed.
End Level.
Print Assumptions iteration.
Print Assumptions interior.
