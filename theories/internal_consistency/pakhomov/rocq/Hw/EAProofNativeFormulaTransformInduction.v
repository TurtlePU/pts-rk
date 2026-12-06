(** Source-indexed Delta0 invariants for native formula-transform tables.
    The witness for Q has target, source and depth in slots zero, one and two. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EAProofSyntaxTable EAProofSyntaxH EAProofSyntaxHGuards
  EAProofSyntaxTransformTables EAProofNativeSyntaxTyping EAProofNativeTransformValues.
Unset Implicit Arguments.

Definition eanf_induction_slots j :=
  match j with 0 => 0 | 1 => 2 | 2 => 1 | S (S (S i)) => S (S (S (S (S i)))) end.
Definition eanf_induction_formula q := Imp (le (Var 0) (Var 1))
  (bounded_forall (Var 1) (bounded_forall (Var 2)
    (Imp (eapt_selected3 (Var 4) (Var 3) (Var 1) (Var 2) (Var 0))
      (Imp (eap_h_formula_graph (Var 2)) (ren eanf_induction_slots q))))).
Definition eanf_induction_property M C table (Q : er_carrier M -> er_carrier M -> er_carrier M -> Prop) x :=
  er_order M x C -> forall depth y, er_order M depth C -> er_order M y C ->
    eant_selected3 M table C depth x y -> eas_h_typed M false x -> Q depth x y.

Lemma eanf_induction_delta0 q : delta0b TEA q = true -> delta0b TEA (eanf_induction_formula q) = true.
Proof.
  intro Hq. apply delta0b_correct in Hq as [Wq Bq].
  assert (Wr : formula_wf TEA (ren eanf_induction_slots q) = true) by (now rewrite formula_wf_ren).
  assert (Br : bounded (ren eanf_induction_slots q)) by (now apply bounded_ren).
  apply delta0b_correct. split.
  - change (andb true (andb true (andb true (andb true (andb true
      (formula_wf TEA (ren eanf_induction_slots q)))))) = true). now rewrite Wr.
  - unfold eanf_induction_formula. apply B_Imp; [apply B_Rel2|].
    apply bounded_forall_bounded, bounded_forall_bounded, B_Imp.
    + unfold eapt_selected3. apply eap_selected_bounded.
    + apply B_Imp; [apply eap_h_diagram_bounded|exact Br].
Qed.

Section Invariant.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eanf_induction_denote q rhoQ C table Q :
  (forall depth x y, er_formula_denote M (er_extend M y (er_extend M x (er_extend M depth rhoQ))) q <-> Q depth x y) ->
  forall x, er_formula_denote M (er_extend M x (er_extend M C (er_extend M table rhoQ))) (eanf_induction_formula q) <->
    eanf_induction_property M C table Q x.
Proof.
  intros HQ x. pose (rho := er_extend M x (er_extend M C (er_extend M table rhoQ))). fold rho.
  assert (Er : forall depth y, er_formula_denote M (er_extend M y (er_extend M depth rho))
      (ren eanf_induction_slots q) <-> Q depth x y).
  { intros depth y. rewrite (er_formula_denote_ren M A), <- (HQ depth x y).
    apply er_formula_valuation_proper; [exact A|]. intros [|[|[|i]]]; apply er_eq_refl, A. }
  assert (Ey : forall depth y, er_formula_denote M (er_extend M y (er_extend M depth rho))
      (Imp (eapt_selected3 (Var 4) (Var 3) (Var 1) (Var 2) (Var 0))
        (Imp (eap_h_formula_graph (Var 2)) (ren eanf_induction_slots q))) <->
      (eant_selected3 M table C depth x y -> eas_h_typed M false x -> Q depth x y)).
  { intros depth y. pose (tau := er_extend M y (er_extend M depth rho)). fold tau.
    change ((er_formula_denote M tau (eapt_selected3 (Var 4) (Var 3) (Var 1) (Var 2) (Var 0)) ->
      er_formula_denote M tau (eap_h_formula_graph (Var 2)) ->
      er_formula_denote M tau (ren eanf_induction_slots q)) <->
      (eant_selected3 M table C depth x y -> eas_h_typed M false x -> Q depth x y)).
    rewrite (eant_selected3_denote M classic HM tau (Var 4) (Var 3) (Var 1) (Var 2) (Var 0)
      table C depth x y ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (eas_h_typed_denote M classic HM tau false (Var 2) x ltac:(enc_eval A)). unfold tau. rewrite Er. reflexivity. }
  assert (Ed : forall depth, er_formula_denote M (er_extend M depth rho)
      (bounded_forall (Var 2)
        (Imp (eapt_selected3 (Var 4) (Var 3) (Var 1) (Var 2) (Var 0))
          (Imp (eap_h_formula_graph (Var 2)) (ren eanf_induction_slots q)))) <->
      forall y, er_order M y C -> eant_selected3 M table C depth x y -> eas_h_typed M false x -> Q depth x y).
  { intro depth. rewrite (enc_bounded_forall_denote M A (er_extend M depth rho) (Var 2) _ C ltac:(enc_eval A)).
    setoid_rewrite (Ey depth). reflexivity. }
  unfold eanf_induction_formula, eanf_induction_property.
  change ((er_formula_denote M rho (le (Var 0) (Var 1)) ->
    er_formula_denote M rho (bounded_forall (Var 1) (bounded_forall (Var 2)
      (Imp (eapt_selected3 (Var 4) (Var 3) (Var 1) (Var 2) (Var 0))
        (Imp (eap_h_formula_graph (Var 2)) (ren eanf_induction_slots q)))))) <->
    (er_order M x C -> forall depth y, er_order M depth C -> er_order M y C ->
      eant_selected3 M table C depth x y -> eas_h_typed M false x -> Q depth x y)).
  rewrite (er_le_values M A rho (Var 0) (Var 1) x C ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A rho (Var 1) _ C ltac:(enc_eval A)).
  setoid_rewrite Ed. split.
  - intros H Hx depth y Hd Hy. exact (H Hx depth Hd y Hy).
  - intros H Hx depth Hd y Hy. exact (H Hx depth y Hd Hy).
Qed.

Theorem eanf_induction_definable C table Q :
  (exists q rhoQ, delta0b TEA q = true /\ forall depth x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M depth rhoQ))) q <-> Q depth x y) ->
  ean_bounded_definable M (eanf_induction_property M C table Q).
Proof.
  intros [q [rhoQ [Hq HQ]]]. exists (eanf_induction_formula q), (er_extend M C (er_extend M table rhoQ)).
  split; [now apply eanf_induction_delta0|now apply eanf_induction_denote].
Qed.
End Invariant.
Print Assumptions eanf_induction_definable.
