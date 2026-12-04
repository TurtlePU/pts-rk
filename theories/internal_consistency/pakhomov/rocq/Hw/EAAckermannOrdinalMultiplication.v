(** Exact full-NAT multiplication on arbitrary native ordinal indices.
    The actual Delta0 invariant compares every output below a supplied
    result ordinal; recursion never assumes closure of an external cut. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EANativeInduction EANativeModelLaws EANativeOrder EANativeCodingAlgebra
  EANativeFieldSemantics EANativeTowerSemantics EAAckermannModelCarrier EAAckermannModel
  EAAckermannOrdinalSemantics EAAckermannOrdinalTrace EAAckermannOrdinalAgreement
  EAAckermannOrdinalNaturals EAAckermannOrdinalInterval EAAckermannOrdinalLookup
  EAAckermannOrdinalAddition EAAckermannOrdinalOperationsSyntax EAAckermannOrdinalOperationHelpers
  HRelationalNaturalClosure HRelationalArithmetic HRelationalArithmeticAddition HRelationalArithmeticOperations.
Unset Implicit Arguments.

Section Multiplication.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (tower width height bound D : er_carrier M) (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z))
  (Hhead : ean_field M tower width (eah_value M D z) D)
  (Htower : ent_tower_trace M tower width height bound).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.
Let H := eah_structure M tower width height bound D z.
Let HH := eah_tower_model M classic HM tower width height bound D z Hz Hhead Htower.

Theorem eom_lookup_agreement k (a : eah_carrier M D) c w l B zb (b : eah_carrier M D)
    d v m C zd (head : eah_carrier M D) :
  eao_ordinal M k (eah_value M D a) -> er_zero M zb -> eao_trace M c w l B ->
  ean_field M c w zb (eah_value M D b) -> er_zero M zd -> eao_trace M d v m C ->
  ean_field M d v zd (eah_value M D head) ->
  forall i, eog_agreement M tower width height bound D z a EOG_Mul c w l d v m k i.
Proof.
  intros Ha Hzb Htb Hfb Hzd Htd Hfd.
  apply (ean_definable_induction M classic HM
    (eog_agreement M tower width height bound D z a EOG_Mul c w l d v m k)).
  - exact (eog_agreement_definable M classic HM tower width height bound D z a c w l d v m k EOG_Mul).
  - intros i Hi Hil x j Hjm y Hx Hy.
    pose proof (eol_lookup_ordinal M classic HM c w l B i _ Htb Hx) as Hox.
    pose proof (eol_lookup_ordinal M classic HM d v m C j _ Htd Hy) as Hoy.
    assert (Hx0 : hra_empty H x).
    { apply (proj2 (eog_empty_index M classic HM tower width height bound D z Hz Hhead Htower i x Hox)), Hi. }
    change (hra_mul H a x y <-> er_multiplication M k i j).
    exact (iff_trans (hra_mul_zero H classic HH a x y
      (eoa_natural M classic HM tower width height bound D z Hz Hhead Htower k a Ha) Hx0)
      (iff_trans (eog_empty_index M classic HM tower width height bound D z Hz Hhead Htower j y Hoy)
        (iff_sym (er_mul_zero_iff M A Base k i j Hi)))).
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
    change (hra_mul H a x y <-> er_multiplication M k si j).
    split.
    + intro Hmul. destruct (proj1 (hra_mul_successor H classic HH a u x y Hux) Hmul)
        as (r & Hr & Hry).
      destruct (hra_add_bounds H classic HH r a y Hry) as [Hle _].
      destruct (eao_ordinal_interval M classic HM j (eah_value M D y) (eah_value M D r) Hoy Hle)
        as (q & Hqj & Hor).
      pose proof (ean_order_transitive M classic HM q j m Hqj Hjm) as Hqm.
      pose proof (proj2 (eol_lookup_exact M classic HM d v m C q _ Htd Hqm) Hor) as Hlookup.
      pose proof (proj1 (IH Hil u q Hqm r Hu Hlookup) Hr) as Hprod.
      pose proof (proj1 (eoa_add_agreement M classic HM tower width height bound D z Hz Hhead Htower
        q k j r a y Hor Ha Hoy) Hry) as Hsum.
      exact (proj2 (er_mul_successor_iff M A Base k i si q j Hsi Hprod) Hsum).
    + intro Hmul. destruct (er_binary_total M A 1 k i) as [q Hprod].
      pose proof (proj1 (er_mul_successor_iff M A Base k i si q j Hsi Hprod) Hmul) as Hsum.
      pose proof (ean_order_transitive M classic HM q j m
        (ean_add_lower_left M classic HM q k j Hsum) Hjm) as Hqm.
      destruct (eog_lookup_representative M classic HM d v m C zd D head q Hzd Htd Hfd Hqm) as [r Hr].
      pose proof (eol_lookup_ordinal M classic HM d v m C q _ Htd Hr) as Hor.
      apply (hra_mul_step H classic HH a u x r y Hux).
      * exact (proj2 (IH Hil u q Hqm r Hu Hr) Hprod).
      * exact (eoa_add_forward M classic HM tower width height bound D z Hz Hhead Htower
          q k j r a y Hor Ha Hoy Hsum).
Qed.

Theorem eom_mul_agreement k l m (a b d : eah_carrier M D) :
  eao_ordinal M k (eah_value M D a) -> eao_ordinal M l (eah_value M D b) ->
  eao_ordinal M m (eah_value M D d) ->
  (hra_mul H a b d <-> er_multiplication M k l m).
Proof.
  intros Ha (c & w & B & zb & Hzb & Htb & Hfb) (e & v & C & zd & Hzd & Htd & Hfd).
  exact (eom_lookup_agreement k a c w l B zb b e v m C zd d Ha Hzb Htb Hfb Hzd Htd Hfd
    l (ean_order_reflexive M classic HM l) b m (ean_order_reflexive M classic HM m) d
    (proj2 (eol_lookup_head M classic HM c w l zb (eah_value M D b) Hzb) Hfb)
    (proj2 (eol_lookup_head M classic HM e v m zd (eah_value M D d) Hzd) Hfd)).
Qed.

(** All three supplied index bounds are explicit: a zero product alone
    need not bound either operand. *)
Theorem eom_mul_defined k l m : er_multiplication M k l m ->
  ~er_order M height k -> ~er_order M height l -> ~er_order M height m ->
  exists a b d : eah_carrier M D,
    eao_ordinal M k (eah_value M D a) /\ eao_ordinal M l (eah_value M D b) /\
    eao_ordinal M m (eah_value M D d) /\ hra_mul H a b d.
Proof.
  intros Hprod Hk Hl Hm.
  destruct (eao_tower_natural_exists M classic HM tower width height bound D z k Hz Hhead Htower Hk)
    as (a & Ha & Hna),
    (eao_tower_natural_exists M classic HM tower width height bound D z l Hz Hhead Htower Hl)
    as (b & Hb & Hnb),
    (eao_tower_natural_exists M classic HM tower width height bound D z m Hz Hhead Htower Hm)
    as (d & Hd & Hnd).
  exists a,b,d. split; [exact Ha|]. split; [exact Hb|]. split; [exact Hd|].
  exact (proj2 (eom_mul_agreement k l m a b d Ha Hb Hd) Hprod).
Qed.

End Multiplication.
Print Assumptions eom_lookup_agreement.
Print Assumptions eom_mul_agreement.
Print Assumptions eom_mul_defined.
