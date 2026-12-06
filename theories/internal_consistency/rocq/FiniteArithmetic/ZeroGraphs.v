(** On named ordinals the outermost lift of each literal full-NAT graph
    handles zero before the recursive interior is inspected. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidFacts
 HSetoidScopedSemantics HNativeFullNatSyntax HFullNatGraphs.
From AppendixA Require FiniteModel FiniteCodes.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable.
Import ListNotations.
Module F:=FiniteModel.
Unset Implicit Arguments.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation sat := (hs_formula_denote M).

Lemma natural rho a i (fit:i<=k)(name:Atoms.names k(hs_term_denote M rho a)i) : sat rho(hns_nat a).
Proof. unfold hns_nat;rewrite hss_instantiate1_denote,Ordinals.nat_form.
 exact(Ordinals.nat_value k _ i fit name). Qed.
Lemma empty_named x i (name:Atoms.names k x i) : hss_empty M x <-> i=0.
Proof.
 destruct i as [|i];split;auto.
 - intros _ z mem;change(FiniteCodes.member(F.val k z)(F.val k x))in mem.
   rewrite name,Ordinals.below in mem;destruct mem as [j [impossible _]];lia.
 - intros empty;exfalso;apply(empty(F.base k));apply(Atoms.member_names k (F.base k) x 0 (S i) eq_refl name);lia.
 - discriminate.
Qed.
Lemma no_previous rho t a tail (none:hss_empty M(hs_term_denote M rho t)) :
 ~sat rho(Ex(Ex(And (successor (Var 1)(ren_term S(ren_term S t))) (And a tail)))).
Proof.
 rewrite F.den_ex;intros [x rest];apply F.den_ex in rest;destruct rest as [y step].
 apply F.den_and in step;destruct step as [edge _]. apply Ordinals.successor in edge.
 rewrite !hs_term_denote_lift in edge. exact(none x (hss_successor_member M (F.base_model k) _ _ edge)).
Qed.
Lemma plus x z (hx:x<=k)(hz:z<=k) :
 hs_template_denote M [GraphTable.slot k x;GraphTable.slot k 0;GraphTable.slot k z]
 h_full_nat_add_template <-> x=z.
Proof.
 pose(a:=GraphTable.slot k x);pose(b:=GraphTable.slot k 0);pose(c:=GraphTable.slot k z).
 pose(rho:=hs_slots M [a;b;c]).
 assert(empty:hss_empty M b)by(apply(empty_named _ 0 (GraphTable.named k 0 (Nat.le_0_l _)));reflexivity).
 unfold hs_template_denote;rewrite hns_add_exact_syntax.
 change(sat rho(hns_add_lift_template(hns_add_stage_template 4)) <-> x=z).
 unfold hns_add_lift_template;rewrite !F.den_and,F.den_or,F.den_and,hss_empty_denote,hss_denote_eq.
 split.
 - intros [_ [_ [_ [[_ eq]|next]]]].
   + symmetry;exact(proj1(Atoms.eq_names k c a z x (GraphTable.named _ _ hz)(GraphTable.named _ _ hx)) eq).
   + exfalso;exact(no_previous rho (Var 1) _ _ empty next).
 - intros ->;repeat apply conj.
   + exact(natural rho (Var 0) z hx (GraphTable.named _ _ hx)).
   + exact(natural rho (Var 1) 0 (Nat.le_0_l _) (GraphTable.named _ _ (Nat.le_0_l _))).
   + exact(natural rho (Var 2) z hz (GraphTable.named _ _ hz)).
   + left;split;[exact empty|reflexivity].
Qed.
Lemma times x z (hx:x<=k)(hz:z<=k) :
 hs_template_denote M [GraphTable.slot k x;GraphTable.slot k 0;GraphTable.slot k z]
 h_full_nat_mul_template <-> z=0.
Proof.
 pose(a:=GraphTable.slot k x);pose(b:=GraphTable.slot k 0);pose(c:=GraphTable.slot k z).
 pose(rho:=hs_slots M [a;b;c]).
 assert(empty:hss_empty M b)by(apply(empty_named _ 0 (GraphTable.named k 0 (Nat.le_0_l _)));reflexivity).
 unfold hs_template_denote;rewrite hns_mul_exact_syntax.
 change(sat rho(hns_mul_lift_template(hns_mul_stage_template 4)) <-> z=0).
 unfold hns_mul_lift_template;rewrite !F.den_and,F.den_or,!F.den_and,F.den_or.
 split.
 - intros [_ [_ [_ [[no _]|[_ next]]]]].
   + exact(proj1(empty_named c z (GraphTable.named _ _ hz))(proj1(hss_empty_denote M rho(Var 2))no)).
   + exfalso;exact(no_previous rho (Var 1) _ _ empty next).
 - intro zero;repeat apply conj.
   + exact(natural rho (Var 0) x hx (GraphTable.named _ _ hx)).
   + exact(natural rho (Var 1) 0 (Nat.le_0_l _) (GraphTable.named _ _ (Nat.le_0_l _))).
   + exact(natural rho (Var 2) z hz (GraphTable.named _ _ hz)).
   + left;split;[apply(proj2(hss_empty_denote M rho(Var 2)));exact(proj2(empty_named c z (GraphTable.named _ _ hz)) zero)|
     right;exact(proj2(hss_empty_denote M rho(Var 1))empty)].
Qed.
Lemma successor_names a c i j (na:Atoms.names k a i)(nc:Atoms.names k c j)(fit:j<=k):
 hss_successor M a c <-> S i=j.
Proof.
 pose(rho:=hs_slots M [a;c]).
 pose proof(Atoms.succ_at k rho 0 0 1 i j na nc fit)as H.
 change(sat rho(RelationalInterpretation.instantiate2 HInterpretation.h_succ_template (Var 0)(Var 1))
   <-> S i=j)in H.
 unfold RelationalInterpretation.instantiate2 in H;rewrite hs_formula_denote_subst in H.
 unfold HInterpretation.h_succ_template in H;rewrite Ordinals.successor in H;exact H.
Qed.
Lemma one c z (name:Atoms.names k c z)(fit:z<=k): hfg_one M c <-> 1=z.
Proof.
 change(sat (hs_slots M [c])(Ex(And(empty (Var 0))(successor (Var 0)(Var 1)))) <-> 1=z).
 rewrite F.den_ex;setoid_rewrite F.den_and;setoid_rewrite hss_empty_denote;setoid_rewrite Ordinals.successor.
 change ((exists t,hss_empty M t /\ hss_successor M t c) <-> 1=z).
 split.
 - intros [t [empty succ]]. pose proof(hss_successor_member M (F.base_model k) t c succ)as mem.
   change (FiniteCodes.member(F.val k t)(F.val k c))in mem.
   rewrite name,Ordinals.below in mem;destruct mem as [i [_ ni]].
   pose proof(proj1(empty_named t i ni)empty)as zero;subst i.
   exact(proj1(successor_names t c 0 z ni name fit)succ).
 - intro eq;exists(F.base k);split.
   + apply(proj2(empty_named (F.base k) 0 eq_refl));reflexivity.
   + apply(proj2(successor_names (F.base k)c 0 z eq_refl name fit));exact eq.
Qed.
Lemma power z (hz:z<=k) :
 hs_template_denote M [GraphTable.slot k 0;GraphTable.slot k z] h_full_nat_exp_template <-> 1=z.
Proof.
 pose(a:=GraphTable.slot k 0);pose(c:=GraphTable.slot k z);pose(rho:=hs_slots M [a;c]).
 assert(empty:hss_empty M a)by(apply(empty_named _ 0 (GraphTable.named k 0 (Nat.le_0_l _)));reflexivity).
 unfold hs_template_denote;rewrite hns_exp_exact_syntax.
 change(sat rho(hns_exp_lift_template(hns_exp_stage_template 4)) <-> 1=z).
 unfold hns_exp_lift_template;rewrite !F.den_and,F.den_or,F.den_and,hss_empty_denote,hfg_one_formula_denote.
 split.
 - intros [_ [_ [[_ yes]|next]]].
   + exact(proj1(one c z (GraphTable.named _ _ hz) hz)yes).
   + exfalso;exact(no_previous rho (Var 0) _ _ empty next).
 - intro eq;repeat apply conj.
   + exact(natural rho (Var 0) 0 (Nat.le_0_l _) (GraphTable.named _ _ (Nat.le_0_l _))).
   + exact(natural rho (Var 1) z hz (GraphTable.named _ _ hz)).
   + left;split;[exact empty|exact(proj2(one c z (GraphTable.named _ _ hz)hz)eq)].
Qed.
End Level.
Print Assumptions plus.
Print Assumptions times.
Print Assumptions power.
