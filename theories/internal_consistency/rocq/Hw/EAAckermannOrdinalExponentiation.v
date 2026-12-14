(** Exact full-NAT exponentiation on arbitrary native ordinal indices.
    The shared Delta0 lookup invariant proves both directions together,
    using only the original EA recurrence and the exact H doubling graph. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EANativeInduction EANativeModelLaws EANativeOrder EANativeCodingAlgebra
  EANativeFieldSemantics EANativeTowerSemantics EANativeTower EAAckermannModelCarrier EAAckermannModel
  EAAckermannOrdinalSemantics EAAckermannOrdinalTrace EAAckermannOrdinalAgreement
  EAAckermannOrdinalNaturals EAAckermannOrdinalInterval EAAckermannOrdinalLookup
  EAAckermannOrdinalAddition EAAckermannOrdinalOperationsSyntax EAAckermannOrdinalOperationHelpers
  HRelationalArithmetic HRelationalArithmeticAddition HRelationalArithmeticOperations.
Unset Implicit Arguments.

Section Exponentiation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (tower width height bound D : er_carrier M) (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z))
  (Hhead : ean_field M tower width (eah_value M D z) D)
  (Htower : ent_tower_trace M tower width height bound).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.
Let H := eah_structure M tower width height bound D z.
Let HH := eah_tower_model M classic HM tower width height bound D z Hz Hhead Htower.

Theorem eoe_lookup_agreement c w l B zb (b : eah_carrier M D)
    d v m C zd (head : eah_carrier M D) :
  er_zero M zb -> eao_trace M c w l B -> ean_field M c w zb (eah_value M D b) ->
  er_zero M zd -> eao_trace M d v m C -> ean_field M d v zd (eah_value M D head) ->
  forall i, eog_agreement M tower width height bound D z z EOG_Exp c w l d v m (eah_value M D z) i.
Proof.
  intros Hzb Htb Hfb Hzd Htd Hfd.
  apply (ean_definable_induction M classic HM
    (eog_agreement M tower width height bound D z z EOG_Exp c w l d v m (eah_value M D z))).
  - exact (eog_agreement_definable M classic HM tower width height bound D z z
      c w l d v m (eah_value M D z) EOG_Exp).
  - intros i Hi Hil x j Hjm y Hx Hy.
    pose proof (eol_lookup_ordinal M classic HM c w l B i _ Htb Hx) as Hox.
    pose proof (eol_lookup_ordinal M classic HM d v m C j _ Htd Hy) as Hoy.
    assert (Hx0 : hra_empty H x).
    { apply (proj2 (eog_empty_index M classic HM tower width height bound D z Hz Hhead Htower i x Hox)), Hi. }
    change (hra_exp H x y <-> er_exponent M i j).
    exact (iff_trans (hra_exp_zero H classic HH x y Hx0)
      (iff_trans (eog_one_index M classic HM tower width height bound D z Hz Hhead Htower i j x y Hi Hox Hoy)
        (iff_sym (er_exp_zero_iff M A Base i j Hi)))).
  - intros i si Hsi IH Hsil x j Hjm y Hx Hy.
    assert (Hil : er_order M i l).
    { exact (ean_order_transitive M classic HM i si l (ean_successor_le M classic HM i si Hsi) Hsil). }
    destruct (eog_lookup_representative M classic HM c w l B zb D b i Hzb Htb Hfb Hil) as [u Hu].
    pose proof (eol_lookup_ordinal M classic HM c w l B i _ Htb Hu) as Hou.
    pose proof (eol_lookup_ordinal M classic HM c w l B si _ Htb Hx) as Hox.
    pose proof (eol_lookup_ordinal M classic HM d v m C j _ Htd Hy) as Hoy.
    assert (Hux : hra_successor H u x).
    { apply (eoa_successor M classic HM tower width height bound D z Hz Hhead Htower u x).
      exact (proj1 (eao_ordinal_successor M classic HM i si _ _ Hou Hox) Hsi). }
    change (hra_exp H x y <-> er_exponent M si j).
    split.
    + intro Hexp. destruct (proj1 (hra_exp_successor H classic HH u x y Hux) Hexp) as (r & Hr & Hry).
      destruct (hra_add_bounds H classic HH r r y Hry) as [Hle _].
      destruct (eao_ordinal_interval M classic HM j (eah_value M D y) (eah_value M D r) Hoy Hle)
        as (q & Hqj & Hor).
      pose proof (ean_order_transitive M classic HM q j m Hqj Hjm) as Hqm.
      pose proof (proj2 (eol_lookup_exact M classic HM d v m C q _ Htd Hqm) Hor) as Hlookup.
      pose proof (proj1 (IH Hil u q Hqm r Hu Hlookup) Hr) as Hpower.
      pose proof (proj1 (eoa_add_agreement M classic HM tower width height bound D z Hz Hhead Htower
        q q j r r y Hor Hor Hoy) Hry) as Hsum.
      exact (proj2 (er_exp_successor_iff M A Base i si q j Hsi Hpower) Hsum).
    + intro Hexp. destruct (er_unary_total M A 1 i) as [q Hpower].
      pose proof (proj1 (er_exp_successor_iff M A Base i si q j Hsi Hpower) Hexp) as Hsum.
      pose proof (ean_order_transitive M classic HM q j m
        (ean_add_lower_left M classic HM q q j Hsum) Hjm) as Hqm.
      destruct (eog_lookup_representative M classic HM d v m C zd D head q Hzd Htd Hfd Hqm) as [r Hr].
      pose proof (eol_lookup_ordinal M classic HM d v m C q _ Htd Hr) as Hor.
      apply (hra_exp_step H classic HH u x r y Hux).
      * exact (proj2 (IH Hil u q Hqm r Hu Hr) Hpower).
      * exact (eoa_add_forward M classic HM tower width height bound D z Hz Hhead Htower
          q q j r r y Hor Hor Hoy Hsum).
Qed.

Theorem eoe_exp_agreement k l (a b : eah_carrier M D) :
  eao_ordinal M k (eah_value M D a) -> eao_ordinal M l (eah_value M D b) ->
  (hra_exp H a b <-> er_exponent M k l).
Proof.
  intros (c & w & B & za & Hza & Hta & Hfa) (d & v & C & zb & Hzb & Htb & Hfb).
  exact (eoe_lookup_agreement c w k B za a d v l C zb b Hza Hta Hfa Hzb Htb Hfb
    k (ean_order_reflexive M classic HM k) a l (ean_order_reflexive M classic HM l) b
    (proj2 (eol_lookup_head M classic HM c w k za (eah_value M D a) Hza) Hfa)
    (proj2 (eol_lookup_head M classic HM d v l zb (eah_value M D b) Hzb) Hfb)).
Qed.

Theorem eoe_exp_defined k l : er_exponent M k l -> ~er_order M height l ->
  exists a b : eah_carrier M D,
    eao_ordinal M k (eah_value M D a) /\ eao_ordinal M l (eah_value M D b) /\ hra_exp H a b.
Proof.
  intros Hexp Hl. assert (Hk : ~er_order M height k).
  { intro Hhk. apply Hl. exact (ean_order_transitive M classic HM height k l Hhk
      (ent_exponent_index_le M classic HM k l Hexp)). }
  destruct (eao_tower_natural_exists M classic HM tower width height bound D z k Hz Hhead Htower Hk)
    as (a & Ha & Hna),
    (eao_tower_natural_exists M classic HM tower width height bound D z l Hz Hhead Htower Hl)
    as (b & Hb & Hnb).
  exists a,b. split; [exact Ha|]. split; [exact Hb|].
  exact (proj2 (eoe_exp_agreement k l a b Ha Hb) Hexp).
Qed.

End Exponentiation.
Print Assumptions eoe_lookup_agreement.
Print Assumptions eoe_exp_agreement.
Print Assumptions eoe_exp_defined.
