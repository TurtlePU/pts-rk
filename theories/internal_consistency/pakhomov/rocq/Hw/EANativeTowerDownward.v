(** Exact downward closure of the coded superexponential cut in every EA
    model.  A suffix is shifted, bounded by its own head, and then recoded
    at precisely that head's width.  No standardness assumption is used. *)
From Hw Require Import Syntax Theories SuperexponentialCut
  EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeAddition EANativeDivision EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeRecodingSemantics
  EANativeRecoding EANativeTowerSemantics EANativeTower
  EANativeTowerBounds EANativeTowerShift.
Unset Implicit Arguments.

Section TowerDownward.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

(** The input need not satisfy a code-capacity bound: recoding proves the
    required strict bound for the resulting canonical-width certificate. *)
Lemma ent_raw_tower_recode c w n B z r : er_zero M z ->
  ean_field M c w n z -> ean_field M c w z r ->
  ent_tower_edges M c w n B -> ent_bounded_tower M n r.
Proof.
  intros Hz Hinit Hhead Hedges.
  pose proof (ent_edges_field_bound M classic HM c w n B z r Hz Hhead Hedges) as Hbound.
  assert (Hfit : enc_fits M c w n r).
  { intros i Hi x _ Hx e He Hex. apply (ent_exp_fits_self M classic HM r e He).
    exact (ean_order_transitive M classic HM e x r Hex (Hbound i x Hi Hx)). }
  destruct (enc_recode_total M classic HM c w r n Hfit) as [d Hd].
  destruct (er_unary_total M A 0 n) as [sn Hsn].
  assert (Hsame : forall i x, er_order M i n ->
      ean_field M c w i x -> ean_field M d r i x).
  { intros i x Hi Hx. exact (enc_same_at M classic HM c w d r n i x
      (proj2 Hd) Hi Hx). }
  assert (Hhead' : ean_field M d r z r).
  { exact (Hsame z r (ean_zero_le M classic HM z n Hz) Hhead). }
  exists d. split.
  - exists z,sn. split; [exact Hz|]. split; [exact Hsn|].
    split; [exact (enc_recoded_length_bound M A c w d r n sn Hsn Hd)|].
    split; [exact (Hsame n z (ean_order_reflexive M classic HM n) Hinit)|].
    split.
    + exists r. split; [exact (ean_order_reflexive M classic HM r)|exact Hhead'].
    + intros i si Hin Hsi Hsin.
      destruct (Hedges i si Hin Hsi Hsin) as [x [y [_ [_ [Hx [Hy Hexp]]]]]].
      exists x,y. split; [exact (Hbound si x Hsin Hx)|].
      split; [exact (Hbound i y Hin Hy)|].
      split; [exact (Hsame si x Hsin Hx)|].
      split; [exact (Hsame i y Hin Hy)|exact Hexp].
  - exists z. now split.
Qed.

Theorem ent_superexp_downward a n :
  ent_superexp M n -> er_order M a n -> ent_superexp M a.
Proof.
  intros [v [c [Htrace Hfinal]]] Han.
  destruct Htrace as [z [sn [Hz [Hsn [Hcap [Hinit [Hhead Hedges]]]]]]].
  destruct (ean_add_interval M classic HM a n Han) as [k Hak].
  pose proof (ean_add_commutative M classic HM a k n Hak) as Hka.
  destruct (er_binary_total M A 1 v k) as [wk Hwk].
  destruct (ean_shift_total M classic HM c wk) as [q [_ Hq]].
  destruct (ean_field_total M classic HM q v z) as [r [_ Hr]].
  exists r. apply (ent_raw_tower_recode q v a v z r Hz).
  - exact (proj2 (ean_shift_field_add M classic HM c v k wk q a n z Hwk Hka Hq) Hinit).
  - exact Hr.
  - exact (ent_shift_tower_edges M classic HM c v n v k a wk q Hka Hwk Hq Hedges).
Qed.

Theorem ent_superexp_downward_valid rho :
  er_formula_denote M rho
    (Imp (superexp_cut_formula (Var 0))
      (Imp (le (Var 1) (Var 0)) (superexp_cut_formula (Var 1)))).
Proof.
  change (er_formula_denote M rho (superexp_cut_formula (Var 0)) ->
    er_formula_denote M rho (le (Var 1) (Var 0)) ->
    er_formula_denote M rho (superexp_cut_formula (Var 1))).
  rewrite (ent_superexp_denote M classic HM rho (Var 0) (rho 0) (er_var_eval M A rho 0)),
    (ent_superexp_denote M classic HM rho (Var 1) (rho 1) (er_var_eval M A rho 1)),
    (er_le_values M A rho (Var 1) (Var 0) (rho 1) (rho 0)
      (er_var_eval M A rho 1) (er_var_eval M A rho 0)).
  exact (ent_superexp_downward (rho 1) (rho 0)).
Qed.

End TowerDownward.

Print Assumptions ent_raw_tower_recode.
Print Assumptions ent_superexp_downward.
Print Assumptions ent_superexp_downward_valid.
