(** Repack the particular reverse Hw tower into ascending binary fields in
    every model of the original EA. All lengths, widths, and codes are
    elements of the same model. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs SuperexponentialCut EAInterpretation
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EANativeModelLaws EANativeOrder EANativeAddition EANativeDivision EANativeCodingAlgebra
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeTowerSemantics
  EANativeTower EANativeTowerBounds EANativeRecoding EANativeCutSum EASumSemantics
  EAAckermannBits EAAckermannComprehensionAlgebra EANativeEvalTactics
  EACodedSatisfactionRecursionSemantics EACodedSatisfactionTabulation.
Import ListNotations.
Unset Implicit Arguments.

Section Model.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Notation "a ≼ b" := (er_order M a b) (at level 70).
Local Notation "a ≈ b" := (er_equality M a b) (at level 70).

Lemma edge_exp c w n B j sj x y :
  ent_tower_edges M c w n B -> er_successor M j sj -> sj ≼ n ->
  ean_field M c w sj x -> ean_field M c w j y -> er_exponent M x y.
Proof.
  intros edges step bound old new.
  destruct (edges j sj (ean_order_transitive M classic HM j sj n
    (ean_successor_le M classic HM _ _ step) bound) step bound)
    as (a & b & _ & _ & ha & hb & e).
  exact (proj1 (er_unary_proper M A 1 a x b y
    (ean_field_unique M classic HM c w sj a x ha old)
    (ean_field_unique M classic HM c w j b y hb new)) e).
Qed.

Definition forward_table h cap w table :=
  h ≼ cap /\ er_successor M cap w /\
  (forall sh, er_successor M h sh -> ean_sequence_bound M table w sh) /\
  (forall i, i ≼ h -> exists x, x ≼ cap /\ ean_field M table w i x) /\
  (forall z o two, er_zero M z -> er_successor M z o -> er_successor M o two ->
    ean_field M table w z two) /\
  (forall i si x y, er_successor M i si -> si ≼ h ->
    ean_field M table w i x -> ean_field M table w si y -> er_exponent M x y).

(** In the row context [i;x;c;w;h] the bounded offset j satisfies j+i=h. *)
Definition reverse_lookup := bounded_exists (Var 4)
  (And (Eq (add (Var 0) (Var 1)) (Var 5))
       (field_formula (Var 3) (Var 4) (Var 0) (Var 2))).
Definition lookup c w h i x := exists j, er_addition M j i h /\ ean_field M c w j x.
Lemma lookup_read c w h i x :
  ecs_bit_step M reverse_lookup (enc_values M [c;w;h]) i x <-> lookup c w h i x.
Proof.
  unfold ecs_bit_step, reverse_lookup, lookup.
  set (rho := er_extend M i (er_extend M x (enc_values M [c;w;h]))).
  rewrite (enc_bounded_exists_denote M classic A rho _ _ h (er_var_eval M A rho 4)).
  split.
  - intros [j [_ body]]. apply (er_and_denote M classic) in body as [e f].
    exists j. split; [apply (proj1 (eas_predicate_binary M A (er_extend M j rho) 0 0 1 5)); exact e|].
    apply (proj1 (ean_field_denote M classic A (er_extend M j rho) _ _ _ _ c w j x
      (er_var_eval M A _ 3) (er_var_eval M A _ 4) (er_var_eval M A _ 0) (er_var_eval M A _ 2))); exact f.
  - intros [j [e f]]. exists j. split; [exact (ean_add_lower_left M classic HM _ _ _ e)|].
    apply (proj2 (er_and_denote M classic _ _ _)). split.
    + apply (proj2 (eas_predicate_binary M A (er_extend M j rho) 0 0 1 5)); exact e.
    + apply (proj2 (ean_field_denote M classic A (er_extend M j rho) _ _ _ _ c w j x
        (er_var_eval M A _ 3) (er_var_eval M A _ 4) (er_var_eval M A _ 0) (er_var_eval M A _ 2))); exact f.
Qed.
Lemma lookup_total c w h i : i ≼ h -> exists x, lookup c w h i x.
Proof.
  intro ih. destruct (ean_add_interval M classic HM i h ih) as [j e].
  destruct (ean_field_total M classic HM c w j) as [x [_ f]]. exists x,j.
  split; [exact (ean_add_commutative M classic HM _ _ _ e)|exact f].
Qed.
Lemma lookup_unique c w h i x y : lookup c w h i x -> lookup c w h i y -> x ≈ y.
Proof.
  intros [j [s f]] [k [t g]]. eapply (ean_field_unique M classic HM); [|exact g].
  exact (enc_field_index M classic HM c w j k x
    (ean_add_cancel_right M classic HM j k i h h s t (er_eq_refl M A h)) f).
Qed.

Theorem recode h sh n z c : er_successor M h sh -> er_successor M sh n ->
  ent_tower_trace M c z n z ->
  exists cap w table, forward_table h cap w table.
Proof.
  intros hs sn (zero & sj & hz & _ & _ & last & head & edges).
  destruct (er_binary_total M A 0 h z) as [cap sum].
  destruct (er_unary_total M A 0 cap) as [w width].
  assert (hc : h ≼ cap) by exact (ean_add_lower_left M classic HM h z cap sum).
  assert (zc : z ≼ cap) by exact (ean_add_lower_right M classic HM h z cap sum).
  pose proof (ean_successor_le M classic HM _ _ hs) as hsh.
  pose proof (ean_successor_le M classic HM _ _ sn) as shn.
  pose proof (ean_order_transitive M classic HM h sh n hsh shn) as hn.
  destruct head as [r [rz hr]].
  assert (bound : forall i x, lookup c z h i x -> x ≼ cap).
  { intros i x [j [s f]].
    pose proof (ean_add_lower_left M classic HM _ _ _ s) as jh.
    pose proof (ent_edges_field_bound M classic HM c z n z zero r hz hr edges j x
      (ean_order_transitive M classic HM _ _ _ jh hn) f) as xr.
    eapply (ean_order_transitive M classic HM); [exact xr|].
    exact (ean_order_transitive M classic HM _ _ _ rz zc). }
  destruct (ecs_bounded_tabulation M classic HM reverse_lookup (enc_values M [c;z;h]) h w
    ltac:(reflexivity)) as [table [capacity entries]].
  { intros i ih. destruct (lookup_total c z h i ih) as [x lx].
    exists x. split; [|apply lookup_read; exact lx]. intro wx.
    apply (ean_successor_strict M classic HM _ _ width).
    exact (ean_order_transitive M classic HM _ _ _ wx (bound i x lx)). }
  assert (read : forall i x, i ≼ h -> (ean_field M table w i x <-> lookup c z h i x)).
  { intros i x ih. destruct (entries i ih) as (u & _ & fu & lu).
    apply lookup_read in lu. split; intro H.
    - destruct lu as [j [sumj fj]]. exists j. split; [exact sumj|].
      exact (enc_field_output M classic HM _ _ _ _ _
        (ean_field_unique M classic HM _ _ _ _ _ fu H) fj).
    - exact (enc_field_output M classic HM _ _ _ _ _
        (lookup_unique _ _ _ _ _ _ lu H) fu). }
  exists cap,w,table. split; [exact hc|]. split; [exact width|]. split; [exact capacity|]. split.
  - intros i ih. destruct (lookup_total c z h i ih) as [x lx].
    exists x. split; [exact (bound i x lx)|apply (read i x ih); exact lx].
  - split.
    + intros zz o two zz0 zo ot. apply (read zz two (ean_zero_le M classic HM _ _ zz0)).
      exists h. split; [apply (proj2 (er_add_zero_iff M A
        (ean_model_base_laws M classic HM) h zz h zz0)), er_eq_refl, A|].
      destruct (ean_field_total M classic HM c z sh) as [u [_ fu]],
               (ean_field_total M classic HM c z h) as [v [_ fv]].
      pose proof (edge_exp c z n z sh n zero u edges sn (ean_order_reflexive M classic HM n) last fu) as eu.
      pose proof (edge_exp c z n z h sh u v edges hs shn fu fv) as ev.
      pose proof (proj1 (er_exp_zero_iff M A (ean_model_base_laws M classic HM) zero u hz) eu) as su.
      pose proof (proj2 (er_unary_proper M A 0 zero zz o o
        (er_zero_unique M A _ _ hz zz0) (er_eq_refl M A _)) zo) as so.
      pose proof (er_unary_unique M A 0 zero u o su so) as uo.
      pose proof (proj1 (er_unary_proper M A 1 u o v v uo (er_eq_refl M A _)) ev) as ov.
      eapply (enc_field_output M classic HM); [|exact fv].
      eapply (er_unary_unique M A 1 o); [exact ov|].
      apply (eaa_exp_one_value M HM); [exists zz; auto|exact ot].
    + intros i si x y is sih fx fy.
      pose proof (ean_order_transitive M classic HM _ _ _ (ean_successor_le M classic HM _ _ is) sih) as ih.
      apply (read si y sih) in fy. destruct fy as [j [sumj fj]].
      destruct (er_unary_total M A 0 j) as [k jk].
      pose proof (proj2 (eaa_add_shift M classic HM j k i si h jk is) sumj) as sumk.
      destruct (ean_field_total M classic HM c z k) as [a [_ fa]].
      assert (la : lookup c z h i a) by (exists k; auto).
      pose proof (lookup_unique _ _ _ _ _ _ la (proj1 (read i x ih) fx)) as ax.
      apply (edge_exp c z n z j k x y edges jk); [|exact (enc_field_output M classic HM _ _ _ _ _ ax fa)|exact fj].
      exact (ean_order_transitive M classic HM _ _ _ (ean_add_lower_left M classic HM _ _ _ sumk) hn).
Qed.

Theorem doubleS_forward_table p : eas_domain M double_superexp_cut_template p ->
  exists h cap w table, ean_half_relation M p h /\ forward_table h cap w table.
Proof.
  intro hp. apply (eanc_double_cut_denote M classic A) in hp as [h [half tower]].
  apply (proj1 (ent_superexp_denote M classic HM (fun _ => h) (Var 0) h
    (er_var_eval M A _ 0))) in tower.
  destruct tower as [a ha]. destruct (er_unary_total M A 0 h) as [sh hs],
    (er_unary_total M A 0 sh) as [n sn], (er_unary_total M A 1 a) as [b ab],
    (er_unary_total M A 1 b) as [z bz].
  pose proof (ent_bounded_tower_successor M classic HM _ _ _ _ sn bz
    (ent_bounded_tower_successor M classic HM _ _ _ _ hs ab ha)) as [c [trace _]].
  destruct (recode _ _ _ _ _ hs sn trace) as (cap & w & table & result).
  exists h,cap,w,table. auto.
Qed.
End Model.
Print Assumptions doubleS_forward_table.
