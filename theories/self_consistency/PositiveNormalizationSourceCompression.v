(** Rank compression supplies a polynomial input cap for the already bounded
    whole-source producer. The cap holds for every closed raw certificate,
    including rejected certificates and failed executions. It bounds the
    declared execution resources, not native auxiliary witnesses or bit time. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes
  SortRenaming RankCompression CertificateSerialization SerializationBounds
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds PositiveNormalizationSourceInput
  PositiveNormalizationSourceExecution PositiveNormalizationSourceResourceBounds
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting.

Module PositiveNormalizationSourceCompression.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceInput.PositiveNormalizationSourceInput
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  PositiveNormalizationSourceResourceBounds.PositiveNormalizationSourceResourceBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting.

Lemma relabel_term_code_bound rho L (HR : forall x, rho x <= L) n (t : Term nat n) :
  code_size (encode_term (relabel rho t)) <=
  3 * S L * code_size (encode_term t).
Proof.
  induction t; cbn [relabel encode_term code_size]; try nia.
  match goal with |- context [encode_nat (rho ?x)] =>
    pose proof (nat_code_value_bound (rho x)); pose proof (HR x) end; nia.
Qed.

Ltac relabeled_term_codes rho L HR :=
  repeat match goal with
  | |- context [code_size (encode_term (relabel rho ?t))] =>
    let k := fresh "k" in let E := fresh "Esize" in let H := fresh "Hsize" in
    remember (code_size (encode_term (relabel rho t))) as k eqn:E;
    pose proof (relabel_term_code_bound rho L HR _ t) as H; rewrite <- E in H
  end.

Lemma relabel_step_code_bound rho L (HR : forall x, rho x <= L) n (p : StepCode n) :
  code_size (encode_step (relabel_step_code rho p)) <=
  3 * S L * code_size (encode_step p).
Proof.
  induction p; cbn [relabel_step_code encode_step code_size];
    relabeled_term_codes rho L HR; nia.
Qed.

Lemma relabel_equality_code_bound rho L (HR : forall x, rho x <= L) n
    (p : EqualityCode n) :
  code_size (encode_equality (relabel_equality rho p)) <=
  3 * S L * code_size (encode_equality p).
Proof.
  induction p; cbn [relabel_equality encode_equality code_size];
    relabeled_term_codes rho L HR; try nia.
  pose proof (relabel_step_code_bound rho L HR _ s); nia.
Qed.

Ltac relabeled_numbers rho L HR :=
  repeat match goal with
  | |- context [code_size (encode_nat (rho ?r))] =>
    let k := fresh "k" in let E := fresh "Esize" in let H := fresh "Hsize" in
    remember (code_size (encode_nat (rho r))) as k eqn:E;
    pose proof (nat_code_value_bound (rho r)) as H; rewrite <- E in H;
    pose proof (HR r)
  end.

Lemma relabel_certificate_code_bound rho L (HR : forall x, rho x <= L) n
    (p : Certificate n) :
  code_size (encode_certificate (relabel_certificate rho p)) <=
  3 * S L * code_size (encode_certificate p).
Proof.
  induction p; cbn [relabel_certificate encode_certificate code_size];
    relabeled_term_codes rho L HR; relabeled_numbers rho L HR; try nia.
  pose proof (relabel_equality_code_bound rho L HR _ e); nia.
Qed.

Lemma index_scope_bound n (i : Fin n) : indexSize i <= n.
Proof. induction i; cbn [indexSize]; lia. Qed.

Lemma relabel_encoding_bound rho L (HR : forall x, rho x <= L) n (t : Term nat n) :
  encodingSize (relabel rho t) <=
  (L + n + code_size (encode_term t) + 1) * code_size (encode_term t).
Proof.
  induction t; cbn [relabel encodingSize encode_term code_size]; try nia.
  - match goal with |- context [rho ?x] => pose proof (HR x) end; nia.
  - match goal with i : Fin _ |- _ => pose proof (index_scope_bound _ i) end; nia.
Qed.

Lemma relabel_encoding_cap rho L (HR : forall x, rho x <= L) n
    (t : Term nat n) K : n + code_size (encode_term t) <= K ->
  encodingSize (relabel rho t) <= (L + K + 1) * code_size (encode_term t).
Proof. intro H; pose proof (relabel_encoding_bound rho L HR _ t); nia. Qed.

Lemma linear_frame_bound F K N a b w :
  1 <= F -> N <= K -> 1 + a + b <= N ->
  w <= 1 + 4*F*N + 8*F*K*a + 8*F*K*b -> w <= 8*F*K*N.
Proof.
  intros HF HK HN HW.
  pose proof (Nat.mul_le_mono_l _ _ (8*F*K) HN).
  assert (HFN : F*N <= F*K) by nia.
  assert (HFK : 1 <= F*K) by nia; nia.
Qed.

Lemma relabel_source_weight_bound rho L (HR : forall x, rho x <= L) n
    (p : Certificate n) : forall K, n + code_size (encode_certificate p) <= K ->
  source_weight (relabel_certificate rho p) <=
  8 * (L + K + 1) * K * code_size (encode_certificate p).
Proof.
  induction p as [n r|n i A|n A B a b p IHp q IHq|
    n A t B r p IHp q IHq|n f u A B p IHp q IHq|
    n t A B r p IHp q IHq e]; intros K HK;
    match goal with
    | |- source_weight (relabel_certificate rho ?q) <= _ =>
      pose proof (relabel_certificate_code_bound rho L HR _ q) as HC;
      remember (code_size (encode_certificate q)) as N eqn:EN in *
    end;
    set (F := L+K+1) in *;
    assert (HF : 1 <= F) by (unfold F; lia);
    assert (HL : S L <= F) by (unfold F; lia);
    match type of HC with ?c <= _ =>
      assert (HC0 : c <= 3*F*N) by
        (eapply Nat.le_trans; [exact HC|apply Nat.mul_le_mono_r; lia])
    end; clear HC; rename HC0 into HC;
    cbn [encode_certificate code_size] in EN;
    try specialize (IHp K ltac:(lia));
    try specialize (IHq K ltac:(lia)); try fold F in IHp; try fold F in IHq.
  - eapply linear_frame_bound with (a:=0) (b:=0); [exact HF|lia|lia|].
    cbn [relabel_certificate source_weight] in HC |- *; nia.
  - eapply linear_frame_bound with (a:=0) (b:=0); [exact HF|lia|lia|].
    pose proof (relabel_encoding_cap rho L HR _ A K ltac:(lia)) as HA; fold F in HA.
    cbn [relabel_certificate source_weight] in HC |- *; nia.
  - eapply linear_frame_bound with (a:=code_size(encode_certificate p)) (b:=code_size(encode_certificate q));
      [exact HF|lia|lia|].
    pose proof (relabel_encoding_cap rho L HR _ A K ltac:(lia)) as HA;
    pose proof (relabel_encoding_cap rho L HR _ B K ltac:(lia)) as HB; fold F in HA,HB.
    cbn [relabel_certificate source_weight] in HC |- *; nia.
  - eapply linear_frame_bound with (a:=code_size(encode_certificate p)) (b:=code_size(encode_certificate q));
      [exact HF|lia|lia|].
    pose proof (relabel_encoding_cap rho L HR _ A K ltac:(lia)) as HA;
    pose proof (relabel_encoding_cap rho L HR _ t K ltac:(lia)) as HT;
    pose proof (relabel_encoding_cap rho L HR _ B K ltac:(lia)) as HB; fold F in HA,HT,HB.
    cbn [relabel_certificate source_weight] in HC |- *; nia.
  - eapply linear_frame_bound with (a:=code_size(encode_certificate p)) (b:=code_size(encode_certificate q));
      [exact HF|lia|lia|].
    pose proof (relabel_encoding_cap rho L HR _ f K ltac:(lia)) as Hf;
    pose proof (relabel_encoding_cap rho L HR _ u K ltac:(lia)) as Hu;
    pose proof (relabel_encoding_cap rho L HR _ A K ltac:(lia)) as HA;
    pose proof (relabel_encoding_cap rho L HR _ B K ltac:(lia)) as HB; fold F in Hf,Hu,HA,HB.
    assert (HLocal : encodingSize(relabel rho f)+encodingSize(relabel rho u)+
      encodingSize(relabel rho A)+encodingSize(relabel rho B) <= F*N).
    { eapply Nat.le_trans with (m:=F*(code_size(encode_term f)+code_size(encode_term u)+
        code_size(encode_term A)+code_size(encode_term B))).
      - repeat rewrite Nat.mul_add_distr_l; lia.
      - apply Nat.mul_le_mono_l; lia. }
    cbn [relabel_certificate source_weight] in HC |- *; lia.
  - eapply linear_frame_bound with (a:=code_size(encode_certificate p)) (b:=0);
      [exact HF|lia|lia|].
    pose proof (relabel_encoding_cap rho L HR _ t K ltac:(lia)) as HT;
    pose proof (relabel_encoding_cap rho L HR _ A K ltac:(lia)) as HA;
    pose proof (relabel_encoding_cap rho L HR _ B K ltac:(lia)) as HB; fold F in HT,HA,HB.
    cbn [relabel_certificate source_weight] in HC |- *; nia.
Qed.

Definition compressed_input_cap (p : Certificate 0) :=
  64 * (S (code_size (encode_certificate p)))^3.

Theorem compressed_source_input_bound (p : Certificate 0) :
  source_input ε (relabel_certificate (compress (complete_support ε p)) p) <=
  compressed_input_cap p.
Proof.
  set (N := code_size (encode_certificate p)).
  assert (HR : forall x, compress (complete_support ε p) x <= N + 2).
  { intro x; pose proof (compressed_label_bound ε p x).
    pose proof (certificate_labels_encoded_size p).
    cbn [context_labels List.length] in H; unfold N; lia. }
  pose proof (relabel_source_weight_bound _ (N+2) HR _ p N ltac:(unfold N;lia)).
  unfold source_input, compressed_input_cap; cbn [context_weight].
  fold N; cbn [Nat.pow] in *; nia.
Qed.

Theorem source_resource_uniform n (G : Ctx nat n) (p : Certificate n) s :
  source_input G p <= s ->
  run_resource encodeN (produce_run G p) <= source_envelope s.
Proof.
  intro H; eapply Nat.le_trans; [exact (source_resource_bounded _ p G s H)|].
  unfold source_envelope; apply source_budget_mono; [|lia].
  pose proof (source_depth_weight _ p); unfold source_input in H; lia.
Qed.

Theorem compressed_source_resource_bound (p : Certificate 0) :
  run_resource encodeN
    (produce_run ε (relabel_certificate (compress (complete_support ε p)) p)) <=
  source_envelope (compressed_input_cap p).
Proof. apply source_resource_uniform, compressed_source_input_bound. Qed.

Theorem compressed_source_history_bound (p : Certificate 0) :
  code_size (encode_history (execution
    (produce_run ε (relabel_certificate (compress (complete_support ε p)) p)))) <
  6 * source_envelope (compressed_input_cap p).
Proof.
  pose proof (source_execution_code_bound _ ε
    (relabel_certificate (compress (complete_support ε p)) p)).
  pose proof (compressed_source_resource_bound p); lia.
Qed.

End PositiveNormalizationSourceCompression.
Print Assumptions PositiveNormalizationSourceCompression.compressed_source_input_bound.
Print Assumptions PositiveNormalizationSourceCompression.source_resource_uniform.
Print Assumptions PositiveNormalizationSourceCompression.compressed_source_resource_bound.
Print Assumptions PositiveNormalizationSourceCompression.compressed_source_history_bound.
