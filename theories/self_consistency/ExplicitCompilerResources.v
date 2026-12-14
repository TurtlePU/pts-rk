(** Quantitative data contract for the actual full-source translation, in
    ORIGINAL binary length. Producer resource/history bounds are composed
    separately from any execution-time or internal arithmetic claim. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ExplicitProofChecker ExplicitSourceCompression ExplicitSourceRanks ExplicitCompilerRanks
  ExplicitCompressedCompiler ExplicitCompilerBudget CertificateMass CertificateRankBounds
  ExplicitCompilerExecution ExplicitCompilerErasure ExplicitCompilerWork ExplicitCompressedSize
  CertificateMassEncoding ProofBinaryCodec PositiveNormalizationSourceInput
  PositiveNormalizationSerialization PositiveNormalizationSourceExecution
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
  PositiveNormalizationSeparatedResources PositiveNormalizationSuppliedTower.

Module ExplicitCompilerResources.
Import ExplicitCompressedCompiler.ExplicitCompressedCompiler
  ExplicitSourceCompression.ExplicitSourceCompression ExplicitSourceRanks.ExplicitSourceRanks
  ExplicitCompilerRanks.ExplicitCompilerRanks ExplicitCompilerBudget.ExplicitCompilerBudget
  CertificateMass.CertificateMass CertificateRankBounds.CertificateRankBounds
  CertificateMassEncoding.CertificateMassEncoding
  PositiveNormalizationSourceInput.PositiveNormalizationSourceInput
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationSeparatedResources.PositiveNormalizationSeparatedResources
  PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Theorem translation_rank c HC n G t A E :
  certificate_rank (translation c HC n G t A E) <= S (code_size c).
Proof.
  unfold translation;apply compiled_rank_bound;unfold compress_typing.
  apply (proj1 (proj2 compressed_literals)).
  exact (original_rank_support c HC n G t A E).
Qed.
Theorem binary_rank p c HC n G t A E : ProofBinaryCodec.decode p=Some c ->
  certificate_rank (translation c HC n G t A E) <= S (ProofBinaryCodec.bitlength p).
Proof.
  intro HD;pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD)).
  pose proof (translation_rank c HC n G t A E);lia.
Qed.

(** This component starts with reconstructed, compressed source data.
    Parsing and compression are charged by their separate executions. *)
Definition translation_run c HC n G t A E :=
  ExplicitCompilerExecution.typing_run
    (compress_typing(accepted_derivation c HC n G t A E)).
Theorem translation_run_value c HC n G t A E :
  ExplicitCompilerExecution.data_term(snd(fst(translation_run c HC n G t A E)))=
  translation c HC n G t A E.
Proof.
  unfold translation_run,translation,ExplicitCertificateCompiler.ExplicitCertificateCompiler.compile.
  pose proof(proj2(proj1(proj2 ExplicitCompilerErasure.compiler_erasure) _ _ _ _
    (compress_typing(accepted_derivation c HC n G t A E))))as H.
  rewrite H;reflexivity.
Qed.
Theorem binary_compilation_work p c HC n G t A E : ProofBinaryCodec.decode p=Some c ->
  snd(translation_run c HC n G t A E)<=
    tower(4*ProofBinaryCodec.bitlength p+4)(ProofBinaryCodec.bitlength p+32).
Proof.
  intro HD;unfold translation_run;apply ExplicitCompilerWork.full_work_tower.
  unfold compress_typing;rewrite(proj1(proj2 ExplicitCompressedSize.compressed_size)).
  eapply Nat.le_trans;[apply accepted_size|pose proof(proj1(ProofBinaryCodec.decoded_size p c HD));lia].
Qed.

Lemma input_polynomial L T M W : L+32<=T -> M<=T ->
  W<=32*(S L+T+1)*T*M -> 1+W<=100*(T+L+2)^4.
Proof.
  intros HT HM HW;set (X:=T+L+2).
  assert (HX : S L+T+1=X) by (unfold X;lia).
  assert (HTX : T<=X) by (unfold X;lia).
  assert (HXP : 1<=X) by (unfold X;lia).
  rewrite HX in HW.
  assert (HW' : W<=32*X*X*X).
  { eapply Nat.le_trans;[exact HW|].
    apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l;exact HTX|lia]. }
  assert (HP : X^3<=X^4) by (apply Nat.pow_le_mono_r;lia).
  change (1+W<=100*X^4).
  assert (H3 : 1+W<=33*X^3) by (cbn [Nat.pow];nia);lia.
Qed.

Section Closed.
Variable c : code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c =
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let q := translation c HC 0 ε t A E.

Theorem binary_source_input p : ProofBinaryCodec.decode p=Some c ->
  source_input ε q <= tower (3*ProofBinaryCodec.bitlength p+3)
    (ProofBinaryCodec.bitlength p+32).
Proof.
  intro HD;set (L:=ProofBinaryCodec.bitlength p);set (T:=tower (3*L) (L+32)).
  assert (HT : L+32<=T).
  { unfold T;change (tower 0 (L+32)<=tower (3*L) (L+32));apply tower_height_monotone;lia. }
  pose proof (binary_structural_bound c HC 0 ε t A E p HD) as HM;fold q L T in HM.
  pose proof (binary_rank p c HC 0 ε t A E HD) as HR;fold q L in HR.
  pose proof (source_weight_cap 0 q (S L) T HR ltac:(cbn;exact HM)) as HW.
  change (1+source_weight q<=tower (3*L+3) (L+32)).
  eapply Nat.le_trans;[eapply input_polynomial;eassumption|].
  eapply Nat.le_trans;[apply polynomial_budget|].
  eapply Nat.le_trans;[apply step_budget_tower;exact HT|].
  unfold T;rewrite <- tower_composition;replace (3+3*L) with (3*L+3) by lia;reflexivity.
Qed.

Definition subject_seed L := 4*(S L)^2+32.

Theorem binary_resources p : ProofBinaryCodec.decode p=Some c ->
  run_resource encodeN (produce_run ε q) <= tower (19*(S(ProofBinaryCodec.bitlength p))^3+149) 2 /\
  code_size (encode_history (execution (produce_run ε q))) <=
    tower (19*(S(ProofBinaryCodec.bitlength p))^3+149) 2.
Proof.
  intro HD;set (L:=ProofBinaryCodec.bitlength p).
  assert (HI : source_input ε q<=tower (3*L+3) (subject_seed L)).
  { eapply Nat.le_trans;[apply binary_source_input;exact HD|].
    apply tower_monotone;unfold subject_seed;cbn [Nat.pow];nia. }
  assert (HS : encodingSize (NativeProofCodes.NativeProofCodes.subject q)<=subject_seed L).
  { eapply Nat.le_trans;[apply binary_subject_bound;exact HD|unfold subject_seed,L;lia]. }
  assert (HC' : NativeProofCodes.NativeProofCodes.check ε q=true).
  { exact (proj1 (translation_checked c HC 0 ε t A E)). }
  destruct (closed_elementary_source_tower q (3*L+3) (subject_seed L) HC' HI HS) as [HR HH].
  assert (HB : tower (3*L+3+4*subject_seed L+18) 2<=tower (19*(S L)^3+149) 2).
  { apply tower_height_monotone;unfold subject_seed;cbn [Nat.pow];nia. }
  split;eapply Nat.le_trans;[exact HR|exact HB|exact HH|exact HB].
Qed.

Theorem binary_resources_supplied p z B : ProofBinaryCodec.decode p=Some c ->
  length_threshold 19 149<=ProofBinaryCodec.bitlength p ->
  2^(ProofBinaryCodec.bitlength p-1)<=z -> tower (z/2) 2<=B ->
  run_resource encodeN (produce_run ε q)<=B /\
  code_size (encode_history (execution (produce_run ε q)))<=B.
Proof.
  intros HD HL HZ HB;destruct (binary_resources p HD) as [HR HH].
  split;eapply supplied_tower_bounds with (a:=19) (b:=149)
    (N:=ProofBinaryCodec.bitlength p) (L:=ProofBinaryCodec.bitlength p) (p:=z);
    eauto;unfold cubic_height;assumption.
Qed.
Theorem binary_resources_small p : ProofBinaryCodec.decode p=Some c ->
  ProofBinaryCodec.bitlength p<length_threshold 19 149 ->
  let B:=tower (cubic_height 19 149 (length_threshold 19 149)) 2 in
  run_resource encodeN (produce_run ε q)<=B /\
  code_size (encode_history (execution (produce_run ε q)))<=B.
Proof.
  intros HD HL B;destruct (binary_resources p HD) as [HR HH].
  split;unfold B;eapply finite_length_bound with (N:=ProofBinaryCodec.bitlength p)
    (L:=ProofBinaryCodec.bitlength p);eauto;unfold cubic_height;assumption.
Qed.
End Closed.
End ExplicitCompilerResources.
Print Assumptions ExplicitCompilerResources.translation_rank.
Print Assumptions ExplicitCompilerResources.translation_run_value.
Print Assumptions ExplicitCompilerResources.binary_compilation_work.
Print Assumptions ExplicitCompilerResources.binary_source_input.
Print Assumptions ExplicitCompilerResources.binary_resources.
Print Assumptions ExplicitCompilerResources.binary_resources_supplied.
Print Assumptions ExplicitCompilerResources.binary_resources_small.
