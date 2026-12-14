From Stdlib Require Import Arith.PeanoNat Lia Setoid Morphisms.
From Hw Require Import Syntax Theories HInterpretation HSetoidSemantics HSetoidFacts.
From AppendixA Require Import FiniteCodes FiniteModel.
From CutTransfer Require Ground.
Module F := FiniteModel.
Unset Implicit Arguments.

Lemma below z n : member z (ordinal n) <-> exists i,i<n /\ z=ordinal i.
Proof.
 induction n as [|n ih].
 - cbn [ordinal];unfold member;rewrite Nat.bits_0;split;[discriminate|intros [i [h _]];lia].
 - rewrite ordinal_succ,ih;split.
   + intros [e|[i [small e]]];[exists n|exists i];split;auto;lia.
   + intros [i [small ->]];destruct(Nat.eq_dec i n)as [->|ne];[now left|right;exists i;split;[lia|reflexivity]].
Qed.
Lemma ordinal_lt i j : i<j -> ordinal i<ordinal j.
Proof. intro h;apply member_smaller,below;exists i;auto. Qed.
Lemma ordinal_inj i j : ordinal i=ordinal j -> i=j.
Proof. intro same;destruct(Nat.lt_trichotomy i j)as [lt|[eq|gt]];auto;
 [pose proof(ordinal_lt i j lt)|pose proof(ordinal_lt j i gt)];lia. Qed.

Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation sat := (hs_formula_denote M).
Lemma successor rho a b : sat rho (Theories.successor a b) <->
 hss_successor M (hs_term_denote M rho a)(hs_term_denote M rho b).
Proof.
 unfold Theories.successor,hss_successor;rewrite hss_denote_all.
 setoid_rewrite F.den_iff;setoid_rewrite F.den_or;setoid_rewrite hss_denote_mem;setoid_rewrite hss_denote_eq.
 cbn [hs_term_denote hs_extend];setoid_rewrite hs_term_denote_lift;reflexivity.
Qed.
Lemma ordinal_form rho : sat rho h_ordinal_template <-> hss_ordinal M(rho 0).
Proof.
 unfold h_ordinal_template,hss_ordinal;rewrite F.den_and.
 setoid_rewrite hss_denote_all;setoid_rewrite hss_denote_imp;setoid_rewrite hss_denote_mem.
 setoid_rewrite hss_transitive_template_denote;reflexivity.
Qed.
Lemma successor_form rho : sat rho h_successor_ordinal_template <->
 exists b,hss_ordinal M b /\ hss_successor M b (rho 0).
Proof. unfold h_successor_ordinal_template;rewrite F.den_ex;setoid_rewrite F.den_and;
 setoid_rewrite ordinal_form;setoid_rewrite successor;reflexivity. Qed.
Lemma nat_form rho : sat rho h_nat_template <-> hss_nat M(rho 0).
Proof.
 unfold h_nat_template,hss_nat;rewrite F.den_and,ordinal_form,hss_denote_all.
 setoid_rewrite hss_denote_imp;setoid_rewrite F.den_or;setoid_rewrite successor_form;
 setoid_rewrite hss_empty_denote;reflexivity.
Qed.
Lemma margin_form m : forall rho,sat rho(h_rank_margin_template m) <-> hss_rank_margin M m(rho 0).
Proof.
 induction m;intro rho;[reflexivity|cbn [h_rank_margin_template hss_rank_margin]].
 rewrite F.den_ex;setoid_rewrite F.den_and;setoid_rewrite hss_denote_mem;setoid_rewrite IHm;reflexivity.
Qed.
Lemma trans_value a i : F.val k a=ordinal i -> hss_transitive M a.
Proof.
 intros val z Hz u Hu;change(member(F.val k z)(F.val k a))in Hz.
 rewrite val,below in Hz;destruct Hz as [j [ji zv]].
 change(member(F.val k u)(F.val k z))in Hu;rewrite zv,below in Hu;destruct Hu as [l [lj uv]].
 change(member(F.val k u)(F.val k a));rewrite val,below;exists l;split;[lia|assumption].
Qed.
Lemma ord_value a i : F.val k a=ordinal i -> hss_ordinal M a.
Proof.
 intro val;split;[apply (trans_value _ _ val)|]. intros z Hz.
 change(member(F.val k z)(F.val k a)) in Hz;rewrite val,below in Hz;destruct Hz as [j [_ v]];apply(trans_value _ _ v).
Qed.
Lemma nat_value a i (fit:i<=k) : F.val k a=ordinal i -> hss_nat M a.
Proof.
 intros val;split;[apply(ord_value _ _ val)|]. intros z Hz.
 assert (named:exists j,j<=i /\ F.val k z=ordinal j).
 { destruct Hz as [mem|eq].
   - change(member(F.val k z)(F.val k a)) in mem;rewrite val,below in mem;destruct mem as [j [lt same]];exists j;split;[lia|assumption].
   - change(z=a) in eq;subst z;exists i;auto. }
 destruct named as [[|j] [bound zv]].
 - right;intros x H;change(member(F.val k x)(F.val k z))in H;rewrite zv,below in H;destruct H as [? [? _]];lia.
 - left;assert(hj:j<=k)by lia;exists(F.ordinal_element k j hj);split;[apply(ord_value (F.ordinal_element k j hj) j eq_refl)|].
   intro x;change(member(F.val k x)(F.val k z) <-> x=F.ordinal_element k j hj \/ member(F.val k x)(ordinal j)).
   rewrite zv,ordinal_succ;split;intros [eq|mem];[left;now apply F.ext|now right|subst;now left|now right].
Qed.
Theorem ordinal_in_domain m rho i (fit:i<=k) (room:i+m<=k) (v:rho 0=F.ordinal_element k i fit) :
 sat rho(h_nat_minus_template m).
Proof. unfold h_nat_minus_template;rewrite F.den_and,nat_form,margin_form,v;split;
 [apply(nat_value (F.ordinal_element k i fit) i fit eq_refl)|apply Ground.room_for_margin;exact room]. Qed.
End Level.
Print Assumptions nat_value.
Print Assumptions ordinal_in_domain.
