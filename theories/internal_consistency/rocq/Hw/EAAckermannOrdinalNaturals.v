(** Every native ordinal trace whose value lies in the bounded H carrier
    denotes an element of the exact fixed H Nat domain.  The proof transfers
    the existing H zero/successor laws through an actual Delta0 predicate. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories HInterpretation EARelationalSemantics
  EARelationalModelLaws EANativeInduction EANativeOrder EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics EANativeTowerSemantics
  EAAckermannBits EAAckermannNumerals EAAckermannVBarLaw EAAckermannModelCarrier
  EAAckermannInterpretationSyntax EAAckermannInterpretation EAAckermannModel
  EAAckermannNumeralsModel EAAckermannOrdinalTrace EAAckermannOrdinalInduction
  HRelationalSemantics HRelationalNaturalClosure.
Unset Implicit Arguments.

Definition eao_nat_predicate := Imp (Not (le (Var 5) (Var 0)))
  (eai_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (fun _ => Var 0) h_nat_template).
Definition eao_nat_parameters M c w n B D :=
  er_extend M c (er_extend M w (er_extend M n (er_extend M B (er_extend M D (fun _ => er_default M))))).

Lemma eao_nat_predicate_delta0 : delta0b TEA eao_nat_predicate = true.
Proof.
  pose proof (eai_formula_delta0 h_nat_template (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)
    (fun _ => Var 0) eq_refl eq_refl eq_refl eq_refl eq_refl (fun _ => eq_refl)) as H.
  apply delta0b_correct in H as [WH BH]. apply delta0b_correct. split.
  - change (true && formula_wf TEA
      (eai_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (fun _ => Var 0) h_nat_template) = true).
    exact WH.
  - apply B_Imp; [apply B_Not, B_Rel2|exact BH].
Qed.

Section NativeNaturals.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (c w n B D : er_carrier M) (z : eah_carrier M D).
Let A := er_model_algebra M HM.
Let H := eah_structure M c w n B D z.

Lemma eao_nat_predicate_denote a :
  er_formula_denote M (er_extend M a (eao_nat_parameters M c w n B D)) eao_nat_predicate <->
  forall Ha : ~er_order M D a, hrn_natural H (exist _ a Ha).
Proof.
  pose (rho := er_extend M a (eao_nat_parameters M c w n B D)). fold rho.
  change ((~ er_formula_denote M rho (le (Var 5) (Var 0)) ->
    er_formula_denote M rho
      (eai_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (fun _ => Var 0) h_nat_template)) <->
    forall Ha : ~er_order M D a, hrn_natural H (exist _ a Ha)).
  rewrite (er_le_values M A rho (Var 5) (Var 0) D a ltac:(enc_eval A) ltac:(enc_eval A)).
  assert (E : forall Ha : ~er_order M D a, er_formula_denote M rho
      (eai_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (fun _ => Var 0) h_nat_template) <->
      hrn_natural H (exist _ a Ha)).
  { intro Ha. apply (eai_formula_denote M classic HM c w n B D z h_nat_template h_nat_template_language);
      enc_eval A. }
  split; intros K Ha; [apply (proj1 (E Ha)), K, Ha|apply (proj2 (E Ha)), K].
Qed.

Theorem eao_ordinal_natural (HH : hr_model H) k a : eao_ordinal M k a ->
  forall Ha : ~er_order M D a, hrn_natural H (exist _ a Ha).
Proof.
  intro Hordinal. apply (proj1 (eao_nat_predicate_denote a)).
  refine (eao_ordinal_formula_induction M classic HM eao_nat_predicate
    (eao_nat_parameters M c w n B D) eao_nat_predicate_delta0 _ _ k a Hordinal).
  - intros q Hq. apply (proj2 (eao_nat_predicate_denote q)). intro HqD.
    apply (hrn_empty_natural H classic HH (exist _ q HqD)).
    apply (proj2 (eaan_empty_denote M classic HM c w n B D z (hr_algebra H HH)
      (fun _ => exist _ q HqD))). intros i. exact (eaa_member_zero M classic HM i q Hq).
  - intros a' b Hsucc IH. apply (proj2 (eao_nat_predicate_denote b)). intro HbD.
    assert (HaD : ~er_order M D a').
    { exact (eav_member_domain M classic HM D b a' HbD (eaa_set_successor_member M HM a' b Hsucc)). }
    apply (hrn_successor_natural H classic HH (exist _ a' HaD) (exist _ b HbD)).
    + exact (proj1 (eao_nat_predicate_denote a') IH HaD).
    + apply (proj2 (eaan_successor_denote M classic HM c w n B D z (hr_algebra H HH)
        (hrn_pair H (exist _ a' HaD) (exist _ b HbD)))). exact Hsucc.
Qed.

End NativeNaturals.

(** Concrete model instantiation: one spare tower level supplies the
    ordinal witness and its membership in the literal H natural domain. *)
Theorem eao_tower_natural_exists M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    c w n B D (z : eah_carrier M D) k :
  er_zero M (eah_value M D z) -> ean_field M c w (eah_value M D z) D ->
  ent_tower_trace M c w n B -> ~er_order M n k ->
  exists a : eah_carrier M D, eao_ordinal M k (eah_value M D a) /\
    er_formula_denote (eah_structure M c w n B D z) (fun _ => a) h_nat_template.
Proof.
  intros Hz HD Htrace Hnk.
  destruct (eao_ordinal_below_tower M classic HM c w n B (eah_value M D z) D k Hz HD Htrace Hnk)
    as [a [Ha Hordinal]]. exists (exist _ a Ha). split; [exact Hordinal|].
  exact (eao_ordinal_natural M classic HM c w n B D z
    (eah_tower_model M classic HM c w n B D z Hz HD Htrace) k a Hordinal Ha).
Qed.

Print Assumptions eao_nat_predicate_delta0.
Print Assumptions eao_ordinal_natural.
Print Assumptions eao_tower_natural_exists.
