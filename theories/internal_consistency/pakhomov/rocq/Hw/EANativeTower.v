(** The zero and successor laws of the unchanged, reverse-coded tower.
    A successor changes the field width by the single bounded recoder and
    prepends the new endpoint.  No iteration on a standard natural number
    or extra induction principle is used. *)
From Hw Require Import Syntax Theories SuperexponentialCut
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeModelLaws EANativeOrder EANativePredecessor EANativeCodingSyntax
  EANativeCodingAlgebra EANativeFieldSemantics EANativeFields
  EANativeRecodingSemantics EANativeRecoding EANativeTowerSemantics.
Unset Implicit Arguments.

Section Towers.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ent_exponent_index_le a e : er_exponent M a e -> er_order M a e.
Proof.
  intro He. destruct (er_unary_total M A 0 a) as [sa Hsa].
  exact (ean_order_transitive M classic HM a sa e
    (ean_successor_le M classic HM a sa Hsa)
    (ean_exponent_index_successor M classic HM a sa e Hsa He)).
Qed.

Lemma ent_exp_fits_self a : enc_exp_fits M a a.
Proof.
  intros e He Hea. destruct (er_unary_total M A 0 a) as [sa Hsa].
  apply (ean_successor_strict M classic HM a sa Hsa).
  exact (ean_order_transitive M classic HM sa e a
    (ean_exponent_index_successor M classic HM a sa e Hsa He) Hea).
Qed.

Lemma ent_exp_fits_widen c w v : er_order M w v ->
  enc_exp_fits M c w -> enc_exp_fits M c v.
Proof.
  intros Hwv Hfit e He Hec. destruct (er_unary_total M A 1 w) as [d Hd].
  apply (Hfit d Hd).
  exact (ean_order_transitive M classic HM d e c
    (ean_exponent_monotone M classic HM w v d e Hd He Hwv) Hec).
Qed.

Lemma ent_trace_recode c w n B d v : ent_tower_trace M c w n B ->
  enc_recoded M c w d v n -> ent_tower_trace M d v n B.
Proof.
  intros [z [sn [Hz [Hsn [Hbound [Hinit [Hhead Hedges]]]]]]] Hrec.
  pose proof (proj2 Hrec) as Hsame.
  exists z,sn. split; [exact Hz|]. split; [exact Hsn|]. split.
  - exact (enc_recoded_length_bound M A c w d v n sn Hsn Hrec).
  - split.
    + exact (enc_same_at M classic HM c w d v n n z Hsame
        (ean_order_reflexive M classic HM n) Hinit).
    + split.
      * destruct Hhead as [r [Hr Hf]]. exists r. split; [exact Hr|].
        exact (enc_same_at M classic HM c w d v n z r Hsame
          (ean_zero_le M classic HM z n Hz) Hf).
      * intros i si Hi Hsi Hsin. destruct (Hedges i si Hi Hsi Hsin)
          as [x [y [Hx [Hy [Hfx [Hfy He]]]]]].
        exists x,y. split; [exact Hx|]. split; [exact Hy|]. split.
        -- exact (enc_same_at M classic HM c w d v n si x Hsame Hsin Hfx).
        -- split; [|exact He].
           exact (enc_same_at M classic HM c w d v n i y Hsame Hi Hfy).
Qed.

Lemma ent_trace_bound_increase c w n B C : er_order M B C ->
  ent_tower_trace M c w n B -> ent_tower_trace M c w n C.
Proof.
  intros HBC [z [sn [Hz [Hsn [Hbound [Hinit [Hhead Hedges]]]]]]].
  exists z,sn. split; [exact Hz|]. split; [exact Hsn|]. split; [exact Hbound|].
  split; [exact Hinit|]. split.
  - destruct Hhead as [r [Hr Hf]]. exists r. split; [|exact Hf].
    exact (ean_order_transitive M classic HM r B C Hr HBC).
  - intros i si Hi Hsi Hsin. destruct (Hedges i si Hi Hsi Hsin)
      as [x [y [Hx [Hy Hrest]]]].
    exists x,y. split; [|split; [|exact Hrest]];
      eapply (ean_order_transitive M classic HM); eassumption.
Qed.

Theorem ent_bounded_tower_zero z : er_zero M z -> ent_bounded_tower M z z.
Proof.
  intro Hz. destruct (er_unary_total M A 0 z) as [o Ho].
  pose proof (ean_field_small M classic HM z z z Hz (ean_zero_fits M classic HM z z Hz)) as Hfield.
  exists z. split.
  - exists z,o. split; [exact Hz|]. split; [exact Ho|]. split.
    + exact (ean_sequence_bound_single M classic HM z z z o Hz Ho
        (ean_zero_fits M classic HM z z Hz)).
    + split; [exact Hfield|]. split.
      * exists z. split; [apply ean_order_reflexive; assumption|exact Hfield].
      * intros i si Hi Hsi Hsiz. exfalso.
        apply (ean_successor_strict M classic HM i si Hsi).
        exact (ean_order_transitive M classic HM si z i Hsiz
          (ean_zero_le M classic HM z i Hz)).
  - exists z. auto.
Qed.

Theorem ent_bounded_tower_successor n sn v ev : er_successor M n sn ->
  er_exponent M v ev -> ent_bounded_tower M n v -> ent_bounded_tower M sn ev.
Proof.
  intros Hsn Hev [c [Htrace [z [Hz Hfinal]]]].
  pose proof (ent_exponent_index_le v ev Hev) as Hv.
  assert (Hfit : enc_fits M c v n ev).
  { intros i Hi r Hr Hfield. apply (ent_exp_fits_widen r v ev Hv).
    exact (ean_field_fits M HM c v i r Hfield). }
  destruct (enc_recode_total M classic HM c v ev n Hfit) as [d Hd].
  pose proof (ent_trace_recode c v n v d ev Htrace Hd) as Hdt.
  destruct Hdt as [z' [sn' [Hz' [Hsn' [Hbound [Hinit [Hhead Hedges]]]]]]].
  assert (Hdi : ean_field M d ev n z).
  { apply (enc_field_output M classic HM d ev n z' z
      (er_zero_unique M A z' z Hz' Hz)), Hinit. }
  assert (Hdf : ean_field M d ev z v).
  { exact (enc_same_at M classic HM c v d ev n z v (proj2 Hd)
      (ean_zero_le M classic HM z n Hz) Hfinal). }
  destruct (ean_prepend_total M HM d ev ev) as [e He],
    (er_unary_total M A 0 sn) as [ssn Hssn].
  pose proof (ent_exp_fits_self ev) as Hefit.
  pose proof (ean_prepend_first M classic HM d ev ev e z Hz Hefit He) as Hefinal.
  exists e. split.
  - exists z,ssn. split; [exact Hz|]. split; [exact Hssn|]. split.
    + apply (ean_prepend_bound M classic HM d ev ev e sn ssn Hssn).
      * exact (enc_recoded_length_bound M A c v d ev n sn Hsn Hd).
      * exact Hefit.
      * exact He.
    + split.
      * exact (ean_prepend_field M classic HM d ev ev e n sn z Hsn Hefit He Hdi).
      * split.
        -- exists ev. split; [apply ean_order_reflexive; assumption|exact Hefinal].
        -- intros i si Hi Hsi Hsin.
           destruct (ean_predecessor_cases M classic HM i) as [Hzi|[j [Hji Hsji]]].
           ++ assert (Hif : ean_field M d ev i v).
              { exact (enc_field_index M classic HM d ev z i v
                  (er_zero_unique M A z i Hz Hzi) Hdf). }
              exists v,ev. split; [exact Hv|].
              split; [apply ean_order_reflexive; assumption|]. split.
              ** exact (ean_prepend_field M classic HM d ev ev e i si v Hsi Hefit He Hif).
              ** split; [|exact Hev].
                 exact (ean_prepend_first M classic HM d ev ev e i Hzi Hefit He).
           ++ assert (Hin : er_order M i n).
              { exact (proj2 (ean_successor_order M classic HM i n si sn Hsi Hsn) Hsin). }
              assert (Hjn : er_order M j n).
              { exact (ean_order_transitive M classic HM j i n Hji Hin). }
              destruct (Hedges j i Hjn Hsji Hin) as [x [y [Hx [Hy [Hfx [Hfy Hex]]]]]].
              exists x,y. split.
              ** exact (ean_order_transitive M classic HM x v ev Hx Hv).
              ** split.
                 --- exact (ean_order_transitive M classic HM y v ev Hy Hv).
                 --- split.
                     +++ exact (ean_prepend_field M classic HM d ev ev e i si x Hsi Hefit He Hfx).
                     +++ split; [|exact Hex].
                         exact (ean_prepend_field M classic HM d ev ev e j i y Hsji Hefit He Hfy).
  - exists z. auto.
Qed.

Theorem ent_tower_zero_valid rho :
  er_formula_denote M rho (bounded_tower_formula zero zero).
Proof.
  destruct (er_zero_total M A) as [z Hz].
  apply (proj2 (ent_bounded_tower_denote M classic HM rho zero zero z z Hz Hz)).
  exact (ent_bounded_tower_zero z Hz).
Qed.

Theorem ent_tower_successor_valid rho :
  er_formula_denote M rho
    (Imp (bounded_tower_formula (Var 0) (Var 1))
      (bounded_tower_formula (succ (Var 0)) (exp2 (Var 1)))).
Proof.
  change (er_formula_denote M rho (bounded_tower_formula (Var 0) (Var 1)) ->
    er_formula_denote M rho (bounded_tower_formula (succ (Var 0)) (exp2 (Var 1)))).
  intro H. destruct (er_unary_total M A 0 (rho 0)) as [sn Hsn],
    (er_unary_total M A 1 (rho 1)) as [ev Hev].
  apply (proj2 (ent_bounded_tower_denote M classic HM rho _ _ sn ev
    (er_fn1_eval M rho 0 (Var 0) (rho 0) sn (er_var_eval M A rho 0) Hsn)
    (er_fn1_eval M rho 1 (Var 1) (rho 1) ev (er_var_eval M A rho 1) Hev))).
  apply (ent_bounded_tower_successor (rho 0) sn (rho 1) ev Hsn Hev).
  exact (proj1 (ent_bounded_tower_denote M classic HM rho _ _ (rho 0) (rho 1)
    (er_var_eval M A rho 0) (er_var_eval M A rho 1)) H).
Qed.

End Towers.

Print Assumptions ent_trace_recode.
Print Assumptions ent_bounded_tower_zero.
Print Assumptions ent_bounded_tower_successor.
Print Assumptions ent_tower_zero_valid.
Print Assumptions ent_tower_successor_valid.
