(** Exact full-NAT addition on arbitrary native ordinal indices in one
    actual bounded H model.  A displayed Delta0 relation synchronizes the
    operand and result traces; no forward interpretation supplier is assumed. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeAddition EANativeDivision EANativeCodingAlgebra
  EANativeFieldSemantics EANativeFields EANativeRecoding EANativeRelationTrace
  EANativeTowerSemantics EAAckermannBits EAAckermannNumerals
  EAAckermannModelCarrier EAAckermannModel EAAckermannNumeralsModel
  EAAckermannOrdinalSemantics EAAckermannOrdinalTrace EAAckermannOrdinalUniqueness
  EAAckermannOrdinalSuffix EAAckermannOrdinalAgreement EAAckermannOrdinalNaturals
  EAAckermannOrdinalSynchronization EAAckermannOrdinalPairInduction EAAckermannOrdinalAdditionSyntax
  HRelationalSemantics HRelationalNaturalClosure HRelationalArithmetic HRelationalArithmeticAddition.
Unset Implicit Arguments.

Section Addition.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (tower width height bound D : er_carrier M) (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z))
  (Hhead : ean_field M tower width (eah_value M D z) D)
  (Htower : ent_tower_trace M tower width height bound).
Let A := er_model_algebra M HM.
Let H := eah_structure M tower width height bound D z.
Let HH := eah_tower_model M classic HM tower width height bound D z Hz Hhead Htower.
Let AH := eah_tower_algebra M classic HM tower width height bound D z Hz Hhead Htower.

Lemma eoa_natural k (a : eah_carrier M D) : eao_ordinal M k (eah_value M D a) -> hrn_natural H a.
Proof.
  destruct a as [a Ha]. intro Hordinal.
  exact (eao_ordinal_natural M classic HM tower width height bound D z HH k a Hordinal Ha).
Qed.

Lemma eoa_empty (a : eah_carrier M D) : er_zero M (eah_value M D a) -> hra_empty H a.
Proof.
  intro Ha. apply (proj2 (eaan_empty_denote M classic HM tower width height bound D z AH (fun _ => a))).
  intros i. exact (eaa_member_zero M classic HM i (eah_value M D a) Ha).
Qed.

Lemma eoa_successor (a b : eah_carrier M D) :
  eaa_set_successor M (eah_value M D a) (eah_value M D b) -> hra_successor H a b.
Proof.
  intro Hab. apply (proj2 (eaan_successor_denote M classic HM tower width height bound D z AH
    (hrn_pair H a b))). exact Hab.
Qed.

Theorem eoa_add_forward k l m (a b d : eah_carrier M D) :
  eao_ordinal M k (eah_value M D a) -> eao_ordinal M l (eah_value M D b) ->
  eao_ordinal M m (eah_value M D d) -> er_addition M k l m -> hra_add H a b d.
Proof.
  intros Ha Hb Hd Hsum.
  destruct Hb as (c & w & B & zb & Hzb & Htb & Hfb).
  destruct Hd as (e & v & C & zd & Hzd & Htd & Hfd).
  assert (Hlm : er_order M l m).
  { exact (ean_add_lower_left M classic HM l k m (ean_add_commutative M classic HM k l m Hsum)). }
  assert (Hbb : forall i x, er_order M i l -> ean_field M c w i x -> ~er_order M D x).
  { intros i x Hi Hx. exact (eao_trace_below_head M classic HM c w l B zb (eah_value M D b) D i x
      Hzb Htb Hfb (eah_value_bound M D b) Hi Hx). }
  assert (Hdd : forall i x, er_order M i l -> ean_field M e v i x -> ~er_order M D x).
  { intros i x Hi Hx. exact (eao_trace_below_head M classic HM e v m C zd (eah_value M D d) D i x
      Hzd Htd Hfd (eah_value_bound M D d) (ean_order_transitive M classic HM i l m Hi Hlm) Hx). }
  apply (proj1 (eoa_add_relation_denote M classic HM tower width height bound D z a b d)).
  refine (eao_trace_pair_induction M classic HM eoa_add_relation_formula
    (eoa_add_parameters M tower width height bound D (eah_value M D a))
    c w l B e v m C eoa_add_relation_delta0 Htb Htd Hlm _ _
    (eah_value M D z) _ (eah_value M D b) (eah_value M D d) _ _).
  - intros x y Hx Hy.
    pose (X := exist (fun x => ~er_order M D x) x (Hbb l x (ean_order_reflexive M classic HM l) Hx)).
    pose (Y := exist (fun y => ~er_order M D y) y (Hdd l y (ean_order_reflexive M classic HM l) Hy)).
    apply (proj2 (eoa_add_relation_denote M classic HM tower width height bound D z a X Y)).
    assert (Hempty : hra_empty H X).
    { apply eoa_empty. destruct Htb as (zz & sl & Hzz & Hsl & Hcap & Hlast & Hrest).
      exact (proj2 (er_zero_proper M A x zz (ean_field_unique M classic HM c w l x zz Hx Hlast)) Hzz). }
    apply (proj2 (hra_add_zero H classic HH a X Y (eoa_natural k a Ha) Hempty)).
    exact (eao_ordinal_unique M classic HM k y (eah_value M D a)
      (eao_trace_suffix M classic HM e v m C zd l k y Hzd Htd
        (ean_add_commutative M classic HM k l m Hsum) Hy) Ha).
  - intros i si x y u q Hi Hsi Hsin Hx Hy Hu Hq Hxy Huq IH.
    pose (X := exist (fun x => ~er_order M D x) x (Hbb si x Hsin Hx)).
    pose (Y := exist (fun y => ~er_order M D y) y (Hbb i y Hi Hy)).
    pose (U := exist (fun u => ~er_order M D u) u (Hdd si u Hsin Hu)).
    pose (Q := exist (fun q => ~er_order M D q) q (Hdd i q Hi Hq)).
    apply (proj2 (eoa_add_relation_denote M classic HM tower width height bound D z a Y Q)).
    apply (hra_add_step H classic HH a X Y U Q).
    + apply eoa_successor. exact Hxy.
    + exact (proj1 (eoa_add_relation_denote M classic HM tower width height bound D z a X U) IH).
    + apply eoa_successor. exact Huq.
  - exact (ean_zero_le M classic HM (eah_value M D z) l Hz).
  - exact (enc_field_index M classic HM c w zb (eah_value M D z) (eah_value M D b)
      (er_zero_unique M A zb (eah_value M D z) Hzb Hz) Hfb).
  - exact (enc_field_index M classic HM e v zd (eah_value M D z) (eah_value M D d)
      (er_zero_unique M A zd (eah_value M D z) Hzd Hz) Hfd).
Qed.

Theorem eoa_add_agreement k l m (a b d : eah_carrier M D) :
  eao_ordinal M k (eah_value M D a) -> eao_ordinal M l (eah_value M D b) ->
  eao_ordinal M m (eah_value M D d) ->
  (hra_add H a b d <-> er_addition M k l m).
Proof.
  intros Ha Hb Hd. split; [|intro Hsum; exact (eoa_add_forward k l m a b d Ha Hb Hd Hsum)].
  intro Hgraph. destruct (hra_add_bounds H classic HH a b d Hgraph) as [_ Hbd].
  assert (Hbd' : er_order M (eah_value M D b) (eah_value M D d)).
  { destruct Hbd as [Hmem|E].
    - exact (eaa_member_index_bound M classic HM _ _ Hmem).
    - exact (proj2 (er_order_proper M A _ _ _ _ E (er_eq_refl M A (eah_value M D d)))
        (ean_order_reflexive M classic HM (eah_value M D d))). }
  pose proof (proj2 (eao_ordinal_order M classic HM l m _ _ Hb Hd) Hbd') as Hlm.
  destruct (ean_add_interval M classic HM l m Hlm) as [j Hlj].
  pose proof (ean_add_commutative M classic HM l j m Hlj) as Hjl.
  destruct (eao_ordinal_downward M classic HM j m (eah_value M D d) Hd
    (ean_add_lower_left M classic HM j l m Hjl)) as (u & Hu & Hud).
  assert (HuD : ~er_order M D u).
  { intro HDu. apply (eah_value_bound M D d). exact (ean_order_transitive M classic HM D u _ HDu Hud). }
  pose (U := exist (fun u => ~er_order M D u) u HuD).
  pose proof (eoa_add_forward j l m U b d Hu Hb Hd Hjl) as Hother.
  pose proof (hra_add_left_cancel H classic HH a U b d Hgraph Hother) as Eau.
  pose proof (proj2 (eao_ordinal_equal M classic HM k j _ _ Ha Hu) Eau) as Ekj.
  exact (proj2 (er_binary_proper M A 0 k j l l m m Ekj (er_eq_refl M A l) (er_eq_refl M A m)) Hjl).
Qed.

(** The result index supplies an explicit common tower resource for all
    three graph arguments. *)
Theorem eoa_add_defined k l m : er_addition M k l m -> ~er_order M height m ->
  exists a b d : eah_carrier M D,
    eao_ordinal M k (eah_value M D a) /\ eao_ordinal M l (eah_value M D b) /\
    eao_ordinal M m (eah_value M D d) /\ hra_add H a b d.
Proof.
  intros Hsum Hm. assert (Hk : ~er_order M height k).
  { intro Hhk. apply Hm. exact (ean_order_transitive M classic HM height k m Hhk
      (ean_add_lower_left M classic HM k l m Hsum)). }
  assert (Hl : ~er_order M height l).
  { intro Hhl. apply Hm. exact (ean_order_transitive M classic HM height l m Hhl
      (ean_add_lower_left M classic HM l k m (ean_add_commutative M classic HM k l m Hsum))). }
  destruct (eao_tower_natural_exists M classic HM tower width height bound D z k Hz Hhead Htower Hk)
    as (a & Ha & Hna),
    (eao_tower_natural_exists M classic HM tower width height bound D z l Hz Hhead Htower Hl)
    as (b & Hb & Hnb),
    (eao_tower_natural_exists M classic HM tower width height bound D z m Hz Hhead Htower Hm)
    as (d & Hd & Hnd).
  exists a,b,d. split; [exact Ha|]. split; [exact Hb|]. split; [exact Hd|].
  exact (eoa_add_forward k l m a b d Ha Hb Hd Hsum).
Qed.

End Addition.
Print Assumptions eoa_add_forward.
Print Assumptions eoa_add_agreement.

Print Assumptions eoa_add_defined.
