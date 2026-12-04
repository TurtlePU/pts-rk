(** The explicit Delta0 invariant for comparing typed word prefixes from
    two independent closed syntax diagrams.  All suffix and output codes
    have the displayed common bound; no semantic induction is postulated. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EAAckermannSyntax EAAckermannBits EAProofSyntaxV1
  EAProofSyntaxTable EAProofPredicateHilbertBindings EAProofNativeHilbertBindings
  EAProofNativeSyntaxValues.
Import ListNotations.
Unset Implicit Arguments.

Definition epr_equal_splits x y l r o :=
  Imp (eap_concat_formula x l o)
    (Imp (eap_concat_formula y r o) (And (Eq x y) (Eq l r))).
Definition epr_compare_formula W x y := bounded_forall W
  (bounded_forall (ren_term S W)
    (bounded_forall (ren_term S (ren_term S W))
      (epr_equal_splits (eph_lift 3 x) (eph_lift 3 y) (Var 2) (Var 1) (Var 0)))).
Definition epr_prefix_formula cap1 cap2 W left right x :=
  Imp (le x cap1) (Imp (eap_selected_formula left x)
    (bounded_forall cap2 (Imp (eap_selected_formula (ren_term S right) (Var 0))
      (epr_compare_formula (ren_term S W) (ren_term S x) (Var 0))))).
Definition epr_prefix_template :=
  epr_prefix_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 0).
Definition epr_types_template := And
  (epr_prefix_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 6) (Var 0))
  (epr_prefix_formula (Var 1) (Var 2) (Var 3) (Var 5) (Var 7) (Var 0)).

Theorem epr_prefix_delta0 : delta0b TEA epr_prefix_template = true.
Proof. reflexivity. Qed.
Theorem epr_prefix_scoped : scoped 6 epr_prefix_template = true.
Proof. reflexivity. Qed.
Theorem epr_types_delta0 : delta0b TEA epr_types_template = true.
Proof. reflexivity. Qed.
Theorem epr_types_scoped : scoped 8 epr_types_template = true.
Proof. reflexivity. Qed.

Definition epr_compare M W x y := forall l r o,
  er_order M l W -> er_order M r W -> er_order M o W ->
  eas_concat_values M x l o -> eas_concat_values M y r o ->
  er_equality M x y /\ er_equality M l r.
Definition epr_prefix_property M cap1 cap2 W left right x :=
  er_order M x cap1 -> eaa_member M x left -> forall y,
    er_order M y cap2 -> eaa_member M y right -> epr_compare M W x y.
Definition epr_types_property M cap1 cap2 W T1 F1 T2 F2 x :=
  epr_prefix_property M cap1 cap2 W T1 T2 x /\
  epr_prefix_property M cap1 cap2 W F1 F2 x.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma epr_equal_splits_denote rho tx ty tl tr to x y l r o :
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  er_term_denote M rho tl l -> er_term_denote M rho tr r -> er_term_denote M rho to o ->
  (er_formula_denote M rho (epr_equal_splits tx ty tl tr to) <->
    (eas_concat_values M x l o -> eas_concat_values M y r o ->
      er_equality M x y /\ er_equality M l r)).
Proof.
  intros Hx Hy Hl Hr Ho. change ((er_formula_denote M rho (eap_concat_formula tx tl to) ->
    er_formula_denote M rho (eap_concat_formula ty tr to) ->
    er_formula_denote M rho (And (Eq tx ty) (Eq tl tr))) <->
    (eas_concat_values M x l o -> eas_concat_values M y r o -> er_equality M x y /\ er_equality M l r)).
  rewrite (eas_concat_values_denote M classic HM rho tx tl to x l o Hx Hl Ho),
    (eas_concat_values_denote M classic HM rho ty tr to y r o Hy Hr Ho),
    (er_and_denote M classic), (er_eq_values M A rho tx ty x y Hx Hy),
    (er_eq_values M A rho tl tr l r Hl Hr). reflexivity.
Qed.

Theorem epr_compare_denote rho tW tx ty W x y :
  er_term_denote M rho tW W -> er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (epr_compare_formula tW tx ty) <-> epr_compare M W x y).
Proof.
  intros HW Hx Hy. unfold epr_compare_formula, epr_compare.
  rewrite (enc_bounded_forall_denote M A rho tW _ W HW).
  assert (E : forall l, er_formula_denote M (er_extend M l rho)
    (bounded_forall (ren_term S tW)
      (bounded_forall (ren_term S (ren_term S tW))
        (epr_equal_splits (eph_lift 3 tx) (eph_lift 3 ty) (Var 2) (Var 1) (Var 0)))) <->
    forall r, er_order M r W -> forall o, er_order M o W ->
      (eas_concat_values M x l o -> eas_concat_values M y r o -> er_equality M x y /\ er_equality M l r)).
  { intro l. rewrite (enc_bounded_forall_denote M A (er_extend M l rho)
      (ren_term S tW) _ W ltac:(ehn_eval A)).
    assert (F : forall r, er_formula_denote M (er_extend M r (er_extend M l rho))
      (bounded_forall (ren_term S (ren_term S tW))
        (epr_equal_splits (eph_lift 3 tx) (eph_lift 3 ty) (Var 2) (Var 1) (Var 0))) <->
      forall o, er_order M o W ->
        (eas_concat_values M x l o -> eas_concat_values M y r o -> er_equality M x y /\ er_equality M l r)).
    { intro r. rewrite (enc_bounded_forall_denote M A (er_extend M r (er_extend M l rho))
        (ren_term S (ren_term S tW)) _ W ltac:(ehn_eval A)).
      setoid_rewrite (fun o => epr_equal_splits_denote
        (er_extend M o (er_extend M r (er_extend M l rho)))
        (eph_lift 3 tx) (eph_lift 3 ty) (Var 2) (Var 1) (Var 0) x y l r o
        ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A)).
      reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. split.
  - intros H l r o Hl Hr Ho. exact (H l Hl r Hr o Ho).
  - intros H l Hl r Hr o Ho. exact (H l r o Hl Hr Ho).
Qed.

Theorem epr_prefix_denote rho tcap1 tcap2 tW tl tr tx cap1 cap2 W left right x :
  er_term_denote M rho tcap1 cap1 -> er_term_denote M rho tcap2 cap2 ->
  er_term_denote M rho tW W -> er_term_denote M rho tl left ->
  er_term_denote M rho tr right -> er_term_denote M rho tx x ->
  (er_formula_denote M rho (epr_prefix_formula tcap1 tcap2 tW tl tr tx) <->
    epr_prefix_property M cap1 cap2 W left right x).
Proof.
  intros HC1 HC2 HW Hl Hr Hx. unfold epr_prefix_formula, epr_prefix_property.
  change ((er_formula_denote M rho (le tx tcap1) ->
    er_formula_denote M rho (eap_selected_formula tl tx) ->
    er_formula_denote M rho (bounded_forall tcap2
      (Imp (eap_selected_formula (ren_term S tr) (Var 0))
        (epr_compare_formula (ren_term S tW) (ren_term S tx) (Var 0))))) <->
    (er_order M x cap1 -> eaa_member M x left -> forall y, er_order M y cap2 ->
      eaa_member M y right -> epr_compare M W x y)).
  rewrite (er_le_values M A rho tx tcap1 x cap1 Hx HC1),
    (eaa_member_denote M classic HM rho tx tl x left Hx Hl),
    (enc_bounded_forall_denote M A rho tcap2 _ cap2 HC2).
  assert (E : forall y, er_formula_denote M (er_extend M y rho)
    (Imp (eap_selected_formula (ren_term S tr) (Var 0))
      (epr_compare_formula (ren_term S tW) (ren_term S tx) (Var 0))) <->
    (eaa_member M y right -> epr_compare M W x y)).
  { intro y. change ((er_formula_denote M (er_extend M y rho)
      (eap_selected_formula (ren_term S tr) (Var 0)) ->
      er_formula_denote M (er_extend M y rho)
        (epr_compare_formula (ren_term S tW) (ren_term S tx) (Var 0))) <->
      (eaa_member M y right -> epr_compare M W x y)).
    rewrite (eaa_member_denote M classic HM (er_extend M y rho) (Var 0) (ren_term S tr)
      y right ltac:(ehn_eval A) ltac:(ehn_eval A)),
      (epr_compare_denote (er_extend M y rho) (ren_term S tW) (ren_term S tx) (Var 0)
        W x y ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem epr_prefix_definable cap1 cap2 W left right :
  ean_bounded_definable M (epr_prefix_property M cap1 cap2 W left right).
Proof.
  exists epr_prefix_template, (enc_values M [cap1;cap2;W;left;right]). split;
    [exact epr_prefix_delta0|]. intro x. apply epr_prefix_denote; ehn_eval A.
Qed.

Theorem epr_types_definable cap1 cap2 W T1 F1 T2 F2 :
  ean_bounded_definable M (epr_types_property M cap1 cap2 W T1 F1 T2 F2).
Proof.
  exists epr_types_template, (enc_values M [cap1;cap2;W;T1;F1;T2;F2]). split;
    [exact epr_types_delta0|]. intro x. unfold epr_types_template, epr_types_property.
  rewrite (er_and_denote M classic).
  pose (tau := er_extend M x (enc_values M [cap1;cap2;W;T1;F1;T2;F2])).
  fold tau.
  rewrite (epr_prefix_denote tau (Var 1) (Var 2) (Var 3) (Var 4) (Var 6) (Var 0)
    cap1 cap2 W T1 T2 x ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A)
    ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A)),
    (epr_prefix_denote tau (Var 1) (Var 2) (Var 3) (Var 5) (Var 7) (Var 0)
    cap1 cap2 W F1 F2 x ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A)
    ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A)). reflexivity.
Qed.
End Denotation.

Print Assumptions epr_prefix_delta0.
Print Assumptions epr_types_delta0.
Print Assumptions epr_prefix_definable.
Print Assumptions epr_types_definable.
