(** One explicit Delta0 invariant for multiplication and exponentiation.
    It compares the exact H graph on two bounded ordinal lookups with the
    original EA operation at their native indices. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas HFullNatGraphs
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeInduction EANativeCodingSyntax EANativeEvalTactics
  EAAckermannModelCarrier EAAckermannInterpretationSyntax EAAckermannInterpretation
  EAAckermannOrdinalLookup HRelationalNaturalClosure HRelationalArithmetic.
Import ListNotations.
Unset Implicit Arguments.

Inductive eog_operation := EOG_Mul | EOG_Exp.
Definition eog_native_term kind k i := match kind with EOG_Mul => mul k i | EOG_Exp => exp2 i end.
Definition eog_native M kind k i j := match kind with
  EOG_Mul => er_multiplication M k i j | EOG_Exp => er_exponent M i j end.
Definition eog_graph H kind a x y := match kind with
  EOG_Mul => hra_mul H a x y | EOG_Exp => hra_exp H x y end.
Definition eog_template kind := match kind with
  EOG_Mul => h_full_nat_mul_template | EOG_Exp => h_full_nat_exp_template end.
Definition eog_slots kind i := match kind with
  | EOG_Mul => match i with 0 => Var 15 | 1 => Var 2 | _ => Var 0 end
  | EOG_Exp => match i with 0 => Var 2 | _ => Var 0 end
  end.
Definition eog_model_formula kind := eai_formula (Var 10) (Var 11) (Var 12) (Var 13) (Var 14)
  (eog_slots kind) (eog_template kind).
Definition eog_induction_matrix kind :=
  Imp (eol_lookup_formula (Var 4) (Var 5) (Var 6) (Var 3) (Var 2))
    (Imp (eol_lookup_formula (Var 7) (Var 8) (Var 9) (Var 1) (Var 0))
      (Iff (eog_model_formula kind) (Eq (Var 1) (eog_native_term kind (Var 16) (Var 3))))).
Definition eog_induction_formula kind := Imp (le (Var 0) (Var 3))
  (eai_forall (Var 11) (bounded_forall (Var 7) (eai_forall (Var 13) (eog_induction_matrix kind)))).
Definition eog_parameters M c w l d v m tower width height bound D a k :=
  enc_values M [c;w;l;d;v;m;tower;width;height;bound;D;a;k].

Lemma eog_imp_delta0 p q : delta0b TEA p = true -> delta0b TEA q = true -> delta0b TEA (Imp p q) = true.
Proof.
  intros Hp Hq. apply delta0b_correct in Hp as [Wp Bp]. apply delta0b_correct in Hq as [Wq Bq].
  apply delta0b_correct. split; [cbn [formula_wf]; now rewrite Wp,Wq|now apply B_Imp].
Qed.
Lemma eog_iff_delta0 p q : delta0b TEA p = true -> delta0b TEA q = true -> delta0b TEA (Iff p q) = true.
Proof. intros Hp Hq. unfold Iff. apply eai_and_delta0; now apply eog_imp_delta0. Qed.
Lemma eog_bounded_forall_delta0 t p : term_wf TEA t = true -> delta0b TEA p = true ->
  delta0b TEA (bounded_forall t p) = true.
Proof.
  intros Ht Hp. apply delta0b_correct in Hp as [Wp Bp]. apply delta0b_correct. split;
    [now apply bounded_forall_language|now apply bounded_forall_bounded].
Qed.
Lemma eog_model_delta0 kind : delta0b TEA (eog_model_formula kind) = true.
Proof. apply eai_formula_delta0; try reflexivity. destruct kind; intros [|[|i]]; reflexivity. Qed.
Lemma eog_matrix_delta0 kind : delta0b TEA (eog_induction_matrix kind) = true.
Proof.
  apply eog_imp_delta0; [apply eol_lookup_delta0; reflexivity|].
  apply eog_imp_delta0; [apply eol_lookup_delta0; reflexivity|].
  apply eog_iff_delta0; [apply eog_model_delta0|destruct kind; reflexivity].
Qed.
Lemma eog_induction_delta0 kind : delta0b TEA (eog_induction_formula kind) = true.
Proof.
  apply eog_imp_delta0; [reflexivity|]. apply eai_forall_delta0; [reflexivity|].
  apply eog_bounded_forall_delta0; [reflexivity|]. apply eai_forall_delta0; [reflexivity|].
  apply eog_matrix_delta0.
Qed.

Definition eog_agreement M tower width height bound D (z a : eah_carrier M D) kind
    c w l d v m k i := er_order M i l -> forall (x : eah_carrier M D) j,
  er_order M j m -> forall y : eah_carrier M D,
  eol_lookup M c w l i (eah_value M D x) -> eol_lookup M d v m j (eah_value M D y) ->
  (eog_graph (eah_structure M tower width height bound D z) kind a x y <-> eog_native M kind k i j).

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (tower width height bound D : er_carrier M) (z a : eah_carrier M D).
Let A := er_model_algebra M HM.
Let H := eah_structure M tower width height bound D z.
Variables c w l d v m k : er_carrier M.
Let params := eog_parameters M c w l d v m tower width height bound D (eah_value M D a) k.
Definition eog_matrix_environment i (x : eah_carrier M D) j (y : eah_carrier M D) :=
  er_extend M (eah_value M D y) (er_extend M j (er_extend M (eah_value M D x) (er_extend M i params))).

Lemma eog_model_denote kind i x j y :
  er_formula_denote M (eog_matrix_environment i x j y) (eog_model_formula kind) <-> eog_graph H kind a x y.
Proof.
  destruct kind; unfold eog_model_formula, eog_template, eog_graph, hra_mul, hra_exp.
  - apply (eai_formula_denote M classic HM tower width height bound D z h_full_nat_mul_template
      h_full_nat_mul_template_language); try (enc_eval A).
    intros [|[|t]]; unfold eog_slots; enc_eval A.
  - apply (eai_formula_denote M classic HM tower width height bound D z h_full_nat_exp_template
      h_full_nat_exp_template_language); try (enc_eval A).
    intros [|t]; unfold eog_slots; enc_eval A.
Qed.

Lemma eog_native_denote kind i x j y :
  er_formula_denote M (eog_matrix_environment i x j y)
    (Eq (Var 1) (eog_native_term kind (Var 16) (Var 3))) <-> eog_native M kind k i j.
Proof.
  rewrite (enc_eq_value M A (eog_matrix_environment i x j y) (Var 1)
    (eog_native_term kind (Var 16) (Var 3)) j ltac:(enc_eval A)).
  destruct kind; cbn [eog_native_term eog_native].
  - exact (erv_binary M A (eog_matrix_environment i x j y) 1 (Var 16) (Var 3) k i j
      ltac:(enc_eval A) ltac:(enc_eval A)).
  - exact (erv_unary M A (eog_matrix_environment i x j y) 1 (Var 3) i j ltac:(enc_eval A)).
Qed.

Lemma eog_matrix_denote kind i x j y :
  er_formula_denote M (eog_matrix_environment i x j y) (eog_induction_matrix kind) <->
  (eol_lookup M c w l i (eah_value M D x) -> eol_lookup M d v m j (eah_value M D y) ->
    (eog_graph H kind a x y <-> eog_native M kind k i j)).
Proof.
  unfold eog_induction_matrix.
  change ((er_formula_denote M (eog_matrix_environment i x j y)
      (eol_lookup_formula (Var 4) (Var 5) (Var 6) (Var 3) (Var 2)) ->
    er_formula_denote M (eog_matrix_environment i x j y)
      (eol_lookup_formula (Var 7) (Var 8) (Var 9) (Var 1) (Var 0)) ->
    er_formula_denote M (eog_matrix_environment i x j y)
      (Iff (eog_model_formula kind) (Eq (Var 1) (eog_native_term kind (Var 16) (Var 3))))) <->
    (eol_lookup M c w l i (eah_value M D x) -> eol_lookup M d v m j (eah_value M D y) ->
      (eog_graph H kind a x y <-> eog_native M kind k i j))).
  rewrite (eol_lookup_denote M classic HM (eog_matrix_environment i x j y)
    (Var 4) (Var 5) (Var 6) (Var 3) (Var 2) c w l i (eah_value M D x)
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (eol_lookup_denote M classic HM (eog_matrix_environment i x j y)
    (Var 7) (Var 8) (Var 9) (Var 1) (Var 0) d v m j (eah_value M D y)
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_iff_denote M classic), eog_model_denote, eog_native_denote. reflexivity.
Qed.

Theorem eog_induction_denote kind i :
  er_formula_denote M (er_extend M i params) (eog_induction_formula kind) <->
  eog_agreement M tower width height bound D z a kind c w l d v m k i.
Proof.
  unfold eog_induction_formula, eog_agreement.
  change ((er_formula_denote M (er_extend M i params) (le (Var 0) (Var 3)) ->
    er_formula_denote M (er_extend M i params)
      (eai_forall (Var 11) (bounded_forall (Var 7) (eai_forall (Var 13) (eog_induction_matrix kind))))) <->
    (er_order M i l -> forall x : eah_carrier M D, forall j, er_order M j m -> forall y : eah_carrier M D,
      eol_lookup M c w l i (eah_value M D x) -> eol_lookup M d v m j (eah_value M D y) ->
      (eog_graph H kind a x y <-> eog_native M kind k i j))).
  rewrite (er_le_values M A (er_extend M i params) (Var 0) (Var 3) i l ltac:(enc_eval A) ltac:(enc_eval A)).
  split.
  - intros HH Hi [x Hx] j Hj [y Hy] HS HT.
    specialize (HH Hi).
    pose proof (proj1 (eai_forall_denote M classic HM (er_extend M i params) (Var 11) _ D
      ltac:(enc_eval A)) HH x Hx) as H1.
    pose proof (proj1 (enc_bounded_forall_denote M A (er_extend M x (er_extend M i params))
      (Var 7) _ m ltac:(enc_eval A)) H1 j Hj) as H2.
    pose proof (proj1 (eai_forall_denote M classic HM (er_extend M j (er_extend M x (er_extend M i params)))
      (Var 13) _ D ltac:(enc_eval A)) H2 y Hy) as H3.
    exact (proj1 (eog_matrix_denote kind i (exist _ x Hx) j (exist _ y Hy)) H3 HS HT).
  - intros HH Hi.
    apply (proj2 (eai_forall_denote M classic HM (er_extend M i params) (Var 11) _ D ltac:(enc_eval A))).
    intros x Hx. apply (proj2 (enc_bounded_forall_denote M A (er_extend M x (er_extend M i params))
      (Var 7) _ m ltac:(enc_eval A))). intros j Hj.
    apply (proj2 (eai_forall_denote M classic HM (er_extend M j (er_extend M x (er_extend M i params)))
      (Var 13) _ D ltac:(enc_eval A))). intros y Hy.
    apply (proj2 (eog_matrix_denote kind i (exist _ x Hx) j (exist _ y Hy))).
    exact (HH Hi (exist _ x Hx) j Hj (exist _ y Hy)).
Qed.

Theorem eog_agreement_definable kind :
  ean_bounded_definable M (eog_agreement M tower width height bound D z a kind c w l d v m k).
Proof.
  exists (eog_induction_formula kind),params. split; [apply eog_induction_delta0|apply eog_induction_denote].
Qed.

End Denotation.
Print Assumptions eog_induction_delta0.
Print Assumptions eog_induction_denote.
Print Assumptions eog_agreement_definable.
