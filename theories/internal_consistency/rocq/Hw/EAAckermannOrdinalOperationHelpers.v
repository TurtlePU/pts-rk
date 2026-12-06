(** Bounded representatives and the zero/one clauses used by the actual
    multiplication and exponentiation index inductions. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAAckermannBits
  EAAckermannExtensionality EAAckermannNumerals EAAckermannModelCarrier EAAckermannModel
  EAAckermannNumeralsModel EAAckermannOrdinalSemantics EAAckermannOrdinalTrace
  EAAckermannOrdinalUniqueness EAAckermannOrdinalSuffix EAAckermannOrdinalAgreement
  EAAckermannOrdinalModel EAAckermannOrdinalLookup EAAckermannOrdinalAddition
  HRelationalNaturalClosure HRelationalArithmetic HRelationalArithmeticOperations.
Unset Implicit Arguments.

Section Representatives.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Theorem eog_lookup_representative c w n B z D (head : eah_carrier M D) i :
  er_zero M z -> eao_trace M c w n B -> ean_field M c w z (eah_value M D head) -> er_order M i n ->
  exists a : eah_carrier M D, eol_lookup M c w n i (eah_value M D a).
Proof.
  intros Hz Htrace Hhead Hi. destruct (eol_lookup_total M classic HM c w n i Hi) as [a Ha].
  pose proof (eol_lookup_below_head M classic HM c w n B z (eah_value M D head) D i a
    Hz Htrace Hhead (eah_value_bound M D head) Ha) as HaD.
  exists (exist _ a HaD). exact Ha.
Qed.
End Representatives.

Section Clauses.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (c w n B D : er_carrier M) (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z))
  (Hhead : ean_field M c w (eah_value M D z) D) (Htrace : ent_tower_trace M c w n B).
Let A := er_model_algebra M HM.
Let H := eah_structure M c w n B D z.
Let HH := eah_tower_model M classic HM c w n B D z Hz Hhead Htrace.
Let AH := eah_tower_algebra M classic HM c w n B D z Hz Hhead Htrace.

Theorem eog_empty_value (a : eah_carrier M D) : hra_empty H a <-> er_zero M (eah_value M D a).
Proof.
  unfold hra_empty. change (er_formula_denote (eah_structure M c w n B D z) (fun _ => a)
    (empty (Var 0)) <-> er_zero M (eah_value M D a)).
  rewrite (eaan_empty_denote M classic HM c w n B D z AH (fun _ => a)).
  change ((forall i, ~eaa_member M i (eah_value M D a)) <-> er_zero M (eah_value M D a)).
  split.
  - intro Ha. assert (E : er_equality M (eah_value M D a) (eah_value M D z)).
    { apply (eaa_extensionality M classic HM). intro i. split; intro Hi; exfalso;
        [exact (Ha i Hi)|exact (eaa_member_zero M classic HM i _ Hz Hi)]. }
    exact (proj2 (er_zero_proper M A _ _ E) Hz).
  - intros Ha i. exact (eaa_member_zero M classic HM i _ Ha).
Qed.

Theorem eog_empty_index i (a : eah_carrier M D) : eao_ordinal M i (eah_value M D a) ->
  (hra_empty H a <-> er_zero M i).
Proof. intro Ha. rewrite eog_empty_value. symmetry. exact (eao_ordinal_zero_iff M classic HM i _ Ha). Qed.

Theorem eog_one_index i j (a b : eah_carrier M D) : er_zero M i ->
  eao_ordinal M i (eah_value M D a) -> eao_ordinal M j (eah_value M D b) ->
  (hra_one H b <-> er_successor M i j).
Proof.
  intros Hi Ha Hb. rewrite (hra_one_successor H classic HH b).
  pose proof (proj1 (eao_ordinal_zero_iff M classic HM i _ Ha) Hi) as Hza.
  split.
  - intros (r & Hr & Hsucc).
    pose proof (proj1 (eog_empty_value r) Hr) as Hzr.
    assert (Hordr : eao_ordinal M i (eah_value M D r)).
    { exact (proj1 (eao_ordinal_value_proper M classic HM i _ _
        (er_zero_unique M A _ _ Hza Hzr)) Ha). }
    apply (proj2 (eao_ordinal_successor M classic HM i j _ _ Hordr Hb)).
    exact (proj1 (eaan_successor_denote M classic HM c w n B D z AH (hrn_pair H r b)) Hsucc).
  - intro Hij. exists a. split; [apply (proj2 (eog_empty_value a)); exact Hza|].
    apply (eoa_successor M classic HM c w n B D z Hz Hhead Htrace a b).
    exact (proj1 (eao_ordinal_successor M classic HM i j _ _ Ha Hb) Hij).
Qed.

End Clauses.
Print Assumptions eog_lookup_representative.
Print Assumptions eog_empty_value.
Print Assumptions eog_one_index.
