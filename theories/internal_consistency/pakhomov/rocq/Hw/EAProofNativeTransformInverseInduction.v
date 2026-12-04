(** The target-indexed counterpart of native transform elimination.  The
    explicit Delta0 witness Q has target in slot zero and source in slot one;
    source terms are not assumed to belong to the H language. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EAProofSyntaxTable EAProofSyntaxH EAProofSyntaxHGuards
  EAProofSyntaxTransformTables EAProofNativeSyntaxTyping EAProofNativeTransformValues.
Unset Implicit Arguments.

Definition eant_inverse_induction_slots j :=
  match j with 0 => 1 | 1 => 0 | S (S i) => S (S (S (S i))) end.
Definition eant_inverse_induction_formula q := Imp (le (Var 0) (Var 1))
  (bounded_forall (Var 1) (Imp (eapt_selected2 (Var 3) (Var 2) (Var 0) (Var 1))
    (Imp (eap_h_term_graph (Var 1)) (ren eant_inverse_induction_slots q)))).
Definition eant_inverse_induction_property M C table
    (Q : er_carrier M -> er_carrier M -> Prop) y :=
  er_order M y C -> forall x, er_order M x C -> eant_selected2 M table C x y ->
    eas_h_typed M true y -> Q x y.

Lemma eant_inverse_induction_delta0 q :
  delta0b TEA q = true -> delta0b TEA (eant_inverse_induction_formula q) = true.
Proof.
  intro Hq. apply delta0b_correct in Hq as [Wq Bq].
  assert (Wr : formula_wf TEA (ren eant_inverse_induction_slots q) = true)
    by (now rewrite formula_wf_ren).
  assert (Br : bounded (ren eant_inverse_induction_slots q)) by (now apply bounded_ren).
  apply delta0b_correct. split.
  - change ((true && (true && (true && (true &&
      formula_wf TEA (ren eant_inverse_induction_slots q))))) = true).
    now rewrite Wr.
  - unfold eant_inverse_induction_formula. apply B_Imp; [apply B_Rel2|].
    apply bounded_forall_bounded, B_Imp.
    + unfold eapt_selected2. apply eap_selected_bounded.
    + apply B_Imp; [apply eap_h_diagram_bounded|exact Br].
Qed.

Section Invariant.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_inverse_induction_denote q rhoQ C table Q :
  (forall x y, er_formula_denote M (er_extend M y (er_extend M x rhoQ)) q <-> Q x y) ->
  forall y, er_formula_denote M (er_extend M y (er_extend M C (er_extend M table rhoQ)))
    (eant_inverse_induction_formula q) <-> eant_inverse_induction_property M C table Q y.
Proof.
  intros HQ y. pose (rho := er_extend M y (er_extend M C (er_extend M table rhoQ))). fold rho.
  assert (Er : forall x, er_formula_denote M (er_extend M x rho)
    (ren eant_inverse_induction_slots q) <-> Q x y).
  { intro x. rewrite (er_formula_denote_ren M A), <- (HQ x y).
    apply er_formula_valuation_proper; [exact A|]. intros [|[|i]]; apply er_eq_refl, A. }
  unfold eant_inverse_induction_formula, eant_inverse_induction_property.
  change ((er_formula_denote M rho (le (Var 0) (Var 1)) ->
    er_formula_denote M rho (bounded_forall (Var 1)
      (Imp (eapt_selected2 (Var 3) (Var 2) (Var 0) (Var 1))
        (Imp (eap_h_term_graph (Var 1)) (ren eant_inverse_induction_slots q))))) <->
    (er_order M y C -> forall x, er_order M x C -> eant_selected2 M table C x y ->
      eas_h_typed M true y -> Q x y)).
  rewrite (er_le_values M A rho (Var 0) (Var 1) y C ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A rho (Var 1) _ C ltac:(enc_eval A)).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (Imp (eapt_selected2 (Var 3) (Var 2) (Var 0) (Var 1))
      (Imp (eap_h_term_graph (Var 1)) (ren eant_inverse_induction_slots q))) <->
    (eant_selected2 M table C x y -> eas_h_typed M true y -> Q x y)).
  { intro x. change ((er_formula_denote M (er_extend M x rho)
      (eapt_selected2 (Var 3) (Var 2) (Var 0) (Var 1)) ->
      er_formula_denote M (er_extend M x rho) (eap_h_term_graph (Var 1)) ->
      er_formula_denote M (er_extend M x rho) (ren eant_inverse_induction_slots q)) <->
      (eant_selected2 M table C x y -> eas_h_typed M true y -> Q x y)).
    rewrite (eant_selected2_denote M classic HM (er_extend M x rho) (Var 3) (Var 2) (Var 0) (Var 1)
      table C x y ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (eas_h_typed_denote M classic HM (er_extend M x rho) true (Var 1) y ltac:(enc_eval A)), Er.
    reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eant_inverse_induction_definable C table Q :
  (exists q rhoQ, delta0b TEA q = true /\ forall x y,
    er_formula_denote M (er_extend M y (er_extend M x rhoQ)) q <-> Q x y) ->
  ean_bounded_definable M (eant_inverse_induction_property M C table Q).
Proof.
  intros [q [rhoQ [Hq HQ]]].
  exists (eant_inverse_induction_formula q), (er_extend M C (er_extend M table rhoQ)).
  split; [now apply eant_inverse_induction_delta0|now apply eant_inverse_induction_denote].
Qed.
End Invariant.
Print Assumptions eant_inverse_induction_definable.
