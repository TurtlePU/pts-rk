(** Literal finite interpretation of the pair, relation and bounded addition
    clauses. Elimination of the encoded existential uses finite search. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Theories Syntax RelationalInterpretation HOrdinalGraphs HInterpretation HSetoidSemantics
 HSetoidFacts HSetoidCardinalSets HNativeBoundedGraphs HNativeAdditionBase
 HNativeAddition HNativeAdditionSyntax HNativeFullNatSyntax HFullNatGraphs.
From AppendixA Require FiniteModel.
From EqualityPatterns Require Ordinals.
Import ListNotations.
Unset Implicit Arguments.
Module F:=FiniteModel.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Opaque And Or Ex Iff mem.
Theorem hcs_pair_template_denote rho :
  hs_formula_denote M rho h_pair_template <-> hcs_pair M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_pair_template, hcs_pair. rewrite hss_denote_all.
  setoid_rewrite (F.den_iff k). setoid_rewrite (F.den_or k).
  setoid_rewrite hss_denote_mem. setoid_rewrite hss_denote_eq.
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_pair_formula_denote rho a b p :
  hs_formula_denote M rho (h_pair_formula a b p) <->
  hcs_pair M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho p).
Proof.
  unfold h_pair_formula. rewrite hss_instance_denote, (hcs_pair_template_denote).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_opair_template_denote rho :
  hs_formula_denote M rho h_opair_template <-> hcs_opair M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_opair_template, hcs_opair.
  repeat setoid_rewrite (F.den_ex k).
  repeat setoid_rewrite (F.den_and k).
  setoid_rewrite (hcs_pair_formula_denote).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_opair_formula_denote rho a b p :
  hs_formula_denote M rho (h_opair_formula a b p) <->
  hcs_opair M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho p).
Proof.
  unfold h_opair_formula. rewrite hss_instance_denote, (hcs_opair_template_denote).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque h_opair_formula.
Theorem hnb_triple_template_denote rho :
  hs_formula_denote M rho h_triple_template <->
  hnb_triple M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_triple_template, hnb_triple. rewrite (F.den_ex k).
  setoid_rewrite (F.den_and k).
  setoid_rewrite (hcs_opair_formula_denote).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hnb_triple_formula_denote rho a b c t :
  hs_formula_denote M rho (h_triple_formula a b c t) <->
  hnb_triple M (hs_term_denote M rho a) (hs_term_denote M rho b)
    (hs_term_denote M rho c) (hs_term_denote M rho t).
Proof.
  unfold h_triple_formula. rewrite hss_instance_denote,
    (hnb_triple_template_denote). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque h_triple_formula.
Theorem hnb_relation_template_denote rho :
  hs_formula_denote M rho h_relation_template <->
  hnb_rel M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_relation_template, hnb_rel. rewrite (F.den_ex k).
  setoid_rewrite (F.den_and k).
  setoid_rewrite (hnb_triple_formula_denote).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hnb_relation_formula_denote rho f a b c :
  hs_formula_denote M rho (h_relation_formula f a b c) <->
  hnb_rel M (hs_term_denote M rho f) (hs_term_denote M rho a)
    (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold h_relation_formula. rewrite hss_instance_denote,
    (hnb_relation_template_denote). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hnb_no_junk_template_denote rho :
  hs_formula_denote M rho h_graph_no_junk_template <->
  hnb_no_junk M (rho 0) (rho 1).
Proof.
  unfold h_graph_no_junk_template, hnb_no_junk.
  rewrite hss_denote_all. setoid_rewrite hss_denote_imp.
  setoid_rewrite (F.den_ex k). setoid_rewrite (F.den_and k).
  setoid_rewrite (F.den_ex k). setoid_rewrite (F.den_and k).
  setoid_rewrite (F.den_ex k). setoid_rewrite (F.den_and k).
  setoid_rewrite hnb_triple_formula_denote.
  cbn [hs_formula_denote hs_term_denote hs_extend mem].
  split; intros H t Ht; specialize (H t Ht).
  - destruct H as [a [Ha [b [Hb [c [Hc H]]]]]]. exists a,b,c. auto.
  - destruct H as [a [b [c [Ha [Hb [Hc H]]]]]].
    exists a. split; [exact Ha|]. exists b. split; [exact Hb|].
    exists c. auto.
Qed.

Theorem hnb_no_junk_formula_denote rho d f :
  hs_formula_denote M rho (h_graph_no_junk_formula d f) <->
  hnb_no_junk M (hs_term_denote M rho d) (hs_term_denote M rho f).
Proof.
  unfold h_graph_no_junk_formula. rewrite hss_instance_denote,
    (hnb_no_junk_template_denote). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque h_relation_formula h_graph_no_junk_formula.
Theorem hna_bounded_down_template_denote rho :
  hs_formula_denote M rho h_add_predecessors_template <->
  hna_bounded_down M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_add_predecessors_template, hna_bounded_down.
  rewrite hss_denote_all. setoid_rewrite hss_denote_imp.
  setoid_rewrite (F.den_ex k).
  setoid_rewrite (F.den_and k).
  setoid_rewrite (hnb_relation_formula_denote).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hna_bounded_down_formula_denote rho d f a b :
  hs_formula_denote M rho (h_add_predecessors_formula d f a b) <->
  hna_bounded_down M (hs_term_denote M rho d) (hs_term_denote M rho f)
    (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold h_add_predecessors_formula. rewrite hss_instance_denote,
    (hna_bounded_down_template_denote). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hna_bounded_union_template_denote rho :
  hs_formula_denote M rho h_add_union_template <->
  hna_bounded_union M (rho 0) (rho 1) (rho 2) (rho 3) (rho 4).
Proof.
  unfold h_add_union_template, hna_bounded_union. rewrite hss_denote_all.
  setoid_rewrite (F.den_iff k).
  setoid_rewrite (F.den_or k).
  setoid_rewrite (F.den_ex k).
  setoid_rewrite (F.den_and k).
  setoid_rewrite (F.den_ex k).
  repeat setoid_rewrite (F.den_and k).
  setoid_rewrite (F.den_or k).
  setoid_rewrite (hnb_relation_formula_denote).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hna_bounded_union_formula_denote rho d f a b c :
  hs_formula_denote M rho (h_add_union_formula d f a b c) <->
  hna_bounded_union M (hs_term_denote M rho d) (hs_term_denote M rho f)
    (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold h_add_union_formula. rewrite hss_instance_denote,
    (hna_bounded_union_template_denote). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Lemma each {X:Type}(p q:X->Prop) : (forall x,p x <-> q x) -> ((forall x,p x)<->forall x,q x).
Proof. firstorder. Qed.
Theorem hna_functional_template_denote rho :
  hs_formula_denote M rho h_graph_functional_template <-> hna_functional M (rho 0).
Proof.
  unfold h_graph_functional_template, hna_functional.
  do 4 (rewrite hss_denote_all;apply each;intro). rewrite hss_denote_imp,(F.den_and k),!hnb_relation_formula_denote.
  cbn [hs_term_denote hs_extend];tauto.
Qed.

Theorem hna_functional_formula_denote rho f :
  hs_formula_denote M rho (h_graph_functional_formula f) <->
  hna_functional M (hs_term_denote M rho f).
Proof.
  unfold h_graph_functional_formula. rewrite hss_instance_denote,
    (hna_functional_template_denote). cbn [h_slots hs_term_denote]. reflexivity.
Qed.


Definition recursion d f := forall a b c, hnb_rel M f a b c <->
  F.inc k a d /\ F.inc k b d /\ F.inc k c d /\
  hna_bounded_down M d f a b /\ hna_bounded_union M d f a b c.
Definition spec d f := hss_ordinal M d /\ hnb_no_junk M d f /\ hna_functional M f /\ recursion d f.
Local Opaque h_add_predecessors_formula h_add_union_formula h_graph_functional_formula.
Lemma rec_formula rho d f :
 hs_formula_denote M rho(h_add_recursion_formula d f) <-> recursion (hs_term_denote M rho d)(hs_term_denote M rho f).
Proof.
 unfold h_add_recursion_formula;rewrite hss_instance_denote.
 unfold h_add_recursion_template,recursion.
 do 3 (rewrite hss_denote_all;apply each;intro). rewrite (F.den_iff k),!(F.den_and k),hnb_relation_formula_denote,
 hna_bounded_down_formula_denote,hna_bounded_union_formula_denote;reflexivity.
Qed.
Local Opaque h_add_recursion_formula.
Lemma ord_at rho a :hs_formula_denote M rho(instantiate1 h_ordinal_template a)<->hss_ordinal M(hs_term_denote M rho a).
Proof. rewrite hss_instantiate1_denote,Ordinals.ordinal_form;reflexivity. Qed.
Lemma margin_at rho a n :hs_formula_denote M rho(instantiate1(h_rank_margin_template n)a)<->hss_rank_margin M n(hs_term_denote M rho a).
Proof. rewrite hss_instantiate1_denote,Ordinals.margin_form;reflexivity. Qed.
Lemma spec_formula rho d f :
 hs_formula_denote M rho(h_add_spec_formula d f)<->spec(hs_term_denote M rho d)(hs_term_denote M rho f).
Proof. unfold h_add_spec_formula;rewrite hss_instance_denote. unfold h_add_spec_template.
 repeat rewrite F.den_and;rewrite ord_at,hnb_no_junk_formula_denote,hna_functional_formula_denote,rec_formula;reflexivity. Qed.
Local Opaque h_add_spec_formula.
Definition interior a b c := exists d,hss_ordinal M d /\ hss_rank_margin M 4 d /\
 exists f,spec d f /\ hnb_rel M f a b c.
Lemma interior_formula rho a b c :
 hs_formula_denote M rho(h_add_interior_formula a b c)<->interior(hs_term_denote M rho a)(hs_term_denote M rho b)(hs_term_denote M rho c).
Proof.
 unfold h_add_interior_formula;rewrite hss_instance_denote.
 unfold h_add_interior_template;rewrite F.den_ex;apply hns_ex_iff;intro d.
 unfold h_add_window_formula;rewrite hss_instance_denote.
 unfold h_add_window_template;rewrite !F.den_and,ord_at,margin_at,F.den_ex.
 setoid_rewrite (F.den_and k);setoid_rewrite spec_formula;setoid_rewrite hnb_relation_formula_denote;reflexivity.
Qed.
End Level.
Print Assumptions rec_formula.
Print Assumptions interior_formula.
