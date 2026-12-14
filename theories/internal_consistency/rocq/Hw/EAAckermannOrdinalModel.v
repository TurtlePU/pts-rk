(** Exact elementary arithmetic in the actual bounded H model.  Supplied
    native ordinal traces determine zero, order and successor, and a finite
    native successor span supplies the literal H rank margin. *)
From Hw Require Import Syntax Theories HInterpretation EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeFieldSemantics EANativeTowerSemantics
  EAAckermannBits EAAckermannExtensionality EAAckermannNumerals
  EAAckermannModelCarrier EAAckermannModel EAAckermannNumeralsModel
  EAAckermannOrdinalTrace EAAckermannOrdinalAgreement EAAckermannOrdinalNaturals.
Unset Implicit Arguments.

Section OrdinalModel.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (c w n B D : er_carrier M) (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z))
  (Hhead : ean_field M c w (eah_value M D z) D)
  (Htrace : ent_tower_trace M c w n B).
Let A := er_model_algebra M HM.
Let H := eah_structure M c w n B D z.
Let AH := eah_tower_algebra M classic HM c w n B D z Hz Hhead Htrace.

Theorem eao_model_zero rho k : eao_ordinal M k (eah_value M D (rho 0)) ->
  (er_formula_denote H rho h_zero_template <-> er_zero M k).
Proof.
  intro Hordinal. unfold h_zero_template, H.
  rewrite (eaan_empty_denote M classic HM c w n B D z AH rho).
  change ((forall i, ~eaa_member M i (eah_value M D (rho 0))) <-> er_zero M k).
  rewrite (eao_ordinal_zero_iff M classic HM k (eah_value M D (rho 0)) Hordinal).
  split.
  - intro Hempty. assert (E : er_equality M (eah_value M D (rho 0)) (eah_value M D z)).
    { apply (eaa_extensionality M classic HM). intro i. split.
      - intro Hi. exfalso. exact (Hempty i Hi).
      - intro Hi. exfalso. exact (eaa_member_zero M classic HM i (eah_value M D z) Hz Hi). }
    exact (proj2 (er_zero_proper M A (eah_value M D (rho 0)) (eah_value M D z) E) Hz).
  - intros Hzero i. exact (eaa_member_zero M classic HM i (eah_value M D (rho 0)) Hzero).
Qed.

Theorem eao_model_order rho k l :
  eao_ordinal M k (eah_value M D (rho 0)) ->
  eao_ordinal M l (eah_value M D (rho 1)) ->
  (er_formula_denote H rho h_order_template <-> er_order M k l).
Proof.
  intros Hk Hl. unfold h_order_template, H. rewrite (er_or_denote (eah_structure M c w n B D z) classic),
    (eaan_member_variables M c w n B D z AH rho 0 1),
    (eaan_equal_variables M c w n B D z AH rho 0 1),
    (eao_ordinal_member M classic HM k l _ _ Hk Hl),
    <- (eao_ordinal_equal M classic HM k l _ _ Hk Hl).
  split.
  - intros [Hnot|E].
    + destruct (ean_order_total M classic HM k l); assumption || contradiction.
    + exact (proj2 (er_order_proper M A k l l l E (er_eq_refl M A l))
        (ean_order_reflexive M classic HM l)).
  - intro Hkl. destruct (er_unary_total M A 0 k) as [sk Hsk].
    destruct (ean_order_discrete M classic HM k l sk Hsk Hkl) as [E|Hskl]; [now right|].
    left. intro Hlk. apply (ean_successor_strict M classic HM k sk Hsk).
    exact (ean_order_transitive M classic HM sk l k Hskl Hlk).
Qed.

Theorem eao_model_successor rho k l :
  eao_ordinal M k (eah_value M D (rho 0)) ->
  eao_ordinal M l (eah_value M D (rho 1)) ->
  (er_formula_denote H rho h_succ_template <-> er_successor M k l).
Proof.
  intros Hk Hl. unfold h_succ_template, H.
  rewrite (eaan_successor_denote M classic HM c w n B D z AH rho).
  symmetry. exact (eao_ordinal_successor M classic HM k l _ _ Hk Hl).
Qed.

Theorem eao_model_rank_margin m k l rho : eaa_index_span M m k l -> ~er_order M n l ->
  eao_ordinal M k (eah_value M D (rho 0)) ->
  er_formula_denote H rho (h_rank_margin_template m).
Proof.
  revert k l rho. induction m as [|m IH]; intros k l rho Hspan Hln Hordinal.
  - cbn [h_rank_margin_template]. apply (proj2 (er_eq_values H AH rho (Var 0) (Var 0)
      (rho 0) (rho 0) (er_var_eval H AH rho 0) (er_var_eval H AH rho 0))), er_eq_refl, AH.
  - destruct Hspan as (sk & Hsk & Hspan).
    assert (Hskn : ~er_order M n sk).
    { intro Hnsk. apply Hln. exact (ean_order_transitive M classic HM n sk l Hnsk
        (eaa_index_span_order M classic HM m sk l Hspan)). }
    destruct (eao_ordinal_below_tower M classic HM c w n B (eah_value M D z) D sk
      Hz Hhead Htrace Hskn) as (a & Ha & Hord).
    cbn [h_rank_margin_template]. rewrite (er_ex_denote H classic).
    exists (exist _ a Ha). rewrite (er_and_denote H classic).
    split.
    + apply (proj2 (eaan_member_variables M c w n B D z AH
        (er_extend H (exist _ a Ha) rho) 1 0)).
      apply (proj2 (eao_ordinal_member M classic HM k sk _ a Hordinal Hord)).
      exact (ean_successor_strict M classic HM k sk Hsk).
    + exact (IH sk l (er_extend H (exist _ a Ha) rho) Hspan Hln Hord).
Qed.

Theorem eao_tower_margin_exists m k l : eaa_index_span M m k l -> ~er_order M n l ->
  exists a : eah_carrier M D, eao_ordinal M k (eah_value M D a) /\
    er_formula_denote H (fun _ => a) (h_nat_minus_template m).
Proof.
  intros Hspan Hln. assert (Hkn : ~er_order M n k).
  { intro Hnk. apply Hln. exact (ean_order_transitive M classic HM n k l Hnk
      (eaa_index_span_order M classic HM m k l Hspan)). }
  destruct (eao_tower_natural_exists M classic HM c w n B D z k Hz Hhead Htrace Hkn)
    as (a & Hordinal & Hnat).
  exists a. split; [exact Hordinal|]. unfold h_nat_minus_template.
  apply (proj2 (er_and_denote H classic (fun _ => a) h_nat_template (h_rank_margin_template m))).
  split; [exact Hnat|exact (eao_model_rank_margin m k l (fun _ => a) Hspan Hln Hordinal)].
Qed.

End OrdinalModel.

Print Assumptions eao_model_zero.
Print Assumptions eao_model_order.
Print Assumptions eao_model_successor.
Print Assumptions eao_model_rank_margin.
Print Assumptions eao_tower_margin_exists.
