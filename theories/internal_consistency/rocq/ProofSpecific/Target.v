(** Which interpretation clauses does the *actual* zero-margin target use? *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Hw Require Syntax Theories RelationalInterpretation FullNATInterpretation.
From PTSHw Require HWFormulaC.
From RankCountermodel Require Certificate.
Module H := Hw.Syntax.
Module R := RelationalInterpretation.

Definition variableb (t : H.term) :=
  match t with H.Var _ => true | _ => false end.

Fixpoint field_only (p : H.formula) : bool :=
  match p with
  | H.Eq a b | H.Rel2 0 a b => variableb a && variableb b
  | H.Imp a b => field_only a && field_only b
  | H.Not a | H.All a => field_only a
  | _ => false
  end.

Lemma pred_variable t : Theories.term_wf Theories.TPred t = variableb t.
Proof. destruct t; reflexivity. Qed.

Lemma variable_subst s t (hs : forall i, variableb (s i) = true) :
  variableb t = true -> variableb (H.subst_term s t) = true.
Proof. destruct t; cbn; auto; discriminate. Qed.

Lemma fields_subst p s :
  field_only p = true -> (forall i, variableb (s i) = true) ->
  field_only (H.subst s p) = true.
Proof.
 revert s; induction p as [a b|r a|[|r] a b|r a b c|a ia b ib|a ia|a ia];
   cbn; intros s hp hs; try discriminate.
 - apply andb_true_iff in hp as [ha hb]. apply andb_true_iff; auto using variable_subst.
 - apply andb_true_iff in hp as [ha hb]. apply andb_true_iff; auto using variable_subst.
 - apply andb_true_iff in hp as [ha hb]. apply andb_true_iff; auto.
 - auto.
 - apply ia; auto. intros [|i]; cbn; auto.
   specialize (hs i); destruct (s i); cbn in *; congruence.
Qed.

Local Abbreviation I := (FullNATInterpretation.full_nat_interpretation 0).
Lemma source_fields p : Theories.formula_wf Theories.TPred p = true ->
  field_only (R.translate I p) = true.
Proof.
 induction p as [a b|r a|r a b|r a b c|a ia b ib|a ia|a ia];
   cbn [Theories.formula_wf R.translate field_only]; intros ok;
   repeat rewrite andb_true_iff in ok; repeat rewrite pred_variable in ok.
 - apply andb_true_iff; tauto.
 - apply fields_subst; [reflexivity|intros [|i]; cbn; tauto].
 - apply fields_subst; [destruct r as [|[|r]]; reflexivity|intros [|[|i]]; cbn; tauto].
 - apply fields_subst; [destruct r; reflexivity|intros [|[|[|i]]]; cbn; tauto].
 - apply andb_true_iff; intuition.
 - auto.
 - change (field_only (R.interp_domain I) && field_only (R.translate I a) = true).
   apply andb_true_iff; split; [reflexivity|auto].
Qed.

Lemma guard_language p : Theories.pi1_pred_sentenceb p = true ->
  Theories.formula_wf Theories.TPred p = true.
Proof. unfold Theories.pi1_pred_sentenceb; rewrite !andb_true_iff; tauto. Qed.

Definition target := FullNATInterpretation.full_nat_translation 0 HWFormulaC.encoded_C.
Theorem target_fields : field_only target = true.
Proof. exact (source_fields _ (guard_language _ HWFormulaC.encoded_C_guard)). Qed.

Theorem hierarchy_uses_more : field_only Certificate.claim = false.
Proof. reflexivity. Qed.

Print Assumptions target_fields.
Print Assumptions hierarchy_uses_more.
