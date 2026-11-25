(** Quantitative data contract for the actual full-source translation, in
    ORIGINAL binary length. Producer resource/history bounds are composed
    separately from any execution-time or internal arithmetic claim. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ExplicitProofChecker ExplicitSourceCompression ExplicitSourceRanks ExplicitCompilerRanks
  ExplicitCompressedCompiler ExplicitTranslationExecution ExplicitCompilerBudget CertificateMass CertificateRankBounds
  ExplicitCompilerExecution ExplicitCompilerErasure ExplicitCompilerWork ExplicitCompressedSize
  CertificateMassEncoding ProofBinaryCodec PositiveNormalizationSourceInput
  PositiveNormalizationSerialization PositiveNormalizationSourceExecution
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
  PositiveNormalizationSeparatedResources PositiveNormalizationSuppliedTower
  ExplicitCompilerResources PositiveNormalizationTowerCompatibility.

Module ExplicitTranslationResources.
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

Section Closed.
Variable c : code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c =
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let q := ExplicitTranslationExecution.output c HC 0 ε t A E.

Theorem binary_source_input p : ProofBinaryCodec.decode p=Some c ->
  source_input ε q <= tower (3*ProofBinaryCodec.bitlength p+3)
    (ProofBinaryCodec.bitlength p+32).
Proof.
  intro HD;set (L:=ProofBinaryCodec.bitlength p);set (T:=tower (3*L) (L+32)).
  assert (HT : L+32<=T).
  { unfold T;change (tower 0 (L+32)<=tower (3*L) (L+32));apply tower_height_monotone;lia. }
  destruct (ExplicitTranslationExecution.binary_data c HC 0 ε t A E p HD)as[HM[HR HS]];fold q L T in HM;fold q L in HR.
  pose proof (source_weight_cap 0 q (S L) T HR ltac:(cbn;exact HM)) as HW.
  change (1+source_weight q<=tower (3*L+3) (L+32)).
  eapply Nat.le_trans;[eapply ExplicitCompilerResources.input_polynomial;eassumption|].
  eapply Nat.le_trans;[apply polynomial_budget|].
  eapply Nat.le_trans;[apply step_budget_tower;exact HT|].
  unfold T;rewrite <- tower_composition;replace (3+3*L) with (3*L+3) by lia;reflexivity.
Qed.

Theorem binary_resources p : ProofBinaryCodec.decode p=Some c ->
  run_resource encodeN (produce_run ε q) <= tower (19*(S(ProofBinaryCodec.bitlength p))^3+149) 2 /\
  code_size (encode_history (execution (produce_run ε q))) <=
    tower (19*(S(ProofBinaryCodec.bitlength p))^3+149) 2.
Proof.
  intro HD;set (L:=ProofBinaryCodec.bitlength p).
  assert (HI : source_input ε q<=tower (3*L+3) (ExplicitCompilerResources.subject_seed L)).
  { eapply Nat.le_trans;[apply binary_source_input;exact HD|].
    apply tower_monotone;unfold ExplicitCompilerResources.subject_seed;cbn [Nat.pow];nia. }
  assert (HS : encodingSize (NativeProofCodes.NativeProofCodes.subject q)<=ExplicitCompilerResources.subject_seed L).
  { eapply Nat.le_trans;[exact (proj2(proj2(ExplicitTranslationExecution.binary_data c HC 0 ε t A E p HD)))|unfold ExplicitCompilerResources.subject_seed,L;lia]. }
  assert (HC' : NativeProofCodes.NativeProofCodes.check ε q=true).
  { exact (proj1 (ExplicitTranslationExecution.output_checked c HC 0 ε t A E)). }
  destruct (closed_elementary_source_tower q (3*L+3) (ExplicitCompilerResources.subject_seed L) HC' HI HS) as [HR HH].
  assert (HB : tower (3*L+3+4*ExplicitCompilerResources.subject_seed L+18) 2<=tower (19*(S L)^3+149) 2).
  { apply tower_height_monotone;unfold ExplicitCompilerResources.subject_seed;cbn [Nat.pow];nia. }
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
Theorem translation_work_resources p:ProofBinaryCodec.decode p=Some c->
 ExplicitTranslationExecution.translation_work c HC 0 ε t A E p<=
 tower(19*(S(ProofBinaryCodec.bitlength p))^3+149)2.
Proof.
 intro HD;eapply Nat.le_trans;[apply ExplicitTranslationExecution.translation_tower;exact HD|].
 eapply Nat.le_trans;[apply PositiveNormalizationTowerCompatibility.tower_seed_to_two|].
 apply tower_height_monotone;cbn [Nat.pow];nia.
Qed.
Theorem all_resources p:ProofBinaryCodec.decode p=Some c->
 ExplicitTranslationExecution.translation_work c HC 0 ε t A E p+
 run_resource encodeN(produce_run ε q)+code_size(encode_history(execution(produce_run ε q)))<=
 tower(19*(S(ProofBinaryCodec.bitlength p))^3+151)2.
Proof.
 intro HD;destruct(binary_resources p HD)as[HR HH];pose proof(translation_work_resources p HD)as HW.
 set(T:=tower(19*(S(ProofBinaryCodec.bitlength p))^3+149)2)in *.
 assert(HT:2<=T).
 { unfold T;change(tower 0 2<=tower(19*(S(ProofBinaryCodec.bitlength p))^3+149)2);
   apply tower_height_monotone;lia. }
 assert(HB:3*T<=2^(2^T)).
 { pose proof(double_le_power T HT)as H1;pose proof(double_le_power(2^T)ltac:(lia))as H2;lia. }
 replace(19*(S(ProofBinaryCodec.bitlength p))^3+151)with
   (S(S(19*(S(ProofBinaryCodec.bitlength p))^3+149)))by lia.
 match goal with|-?lhs<=_=>change(lhs<=2^(2^T))end;lia.
Qed.
Theorem all_resources_supplied p B:ProofBinaryCodec.decode p=Some c->
 length_threshold 19 151<=ProofBinaryCodec.bitlength p->tower(p/2)2<=B->
 ExplicitTranslationExecution.translation_work c HC 0 ε t A E p+
 run_resource encodeN(produce_run ε q)+code_size(encode_history(execution(produce_run ε q)))<=B.
Proof.
 intros HD HL HB;eapply supplied_tower_bounds with(a:=19)(b:=151)
   (N:=ProofBinaryCodec.bitlength p)(L:=ProofBinaryCodec.bitlength p)(p:=p);try eassumption;try reflexivity.
 - unfold cubic_height;apply all_resources;exact HD.
 - rewrite <-(ProofBinaryCodec.decode_exact p c HD);apply ProofBinaryCodec.encoded_lower.
Qed.
Theorem all_resources_small p:ProofBinaryCodec.decode p=Some c->
 ProofBinaryCodec.bitlength p<length_threshold 19 151->
 ExplicitTranslationExecution.translation_work c HC 0 ε t A E p+
 run_resource encodeN(produce_run ε q)+code_size(encode_history(execution(produce_run ε q)))<=
 tower(cubic_height 19 151(length_threshold 19 151))2.
Proof.
 intros HD HL;eapply finite_length_bound with(N:=ProofBinaryCodec.bitlength p)(L:=ProofBinaryCodec.bitlength p);
 try eassumption;try reflexivity;unfold cubic_height;apply all_resources;exact HD.
Qed.
End Closed.
End ExplicitTranslationResources.
Print Assumptions ExplicitTranslationResources.binary_source_input.
Print Assumptions ExplicitTranslationResources.binary_resources.
Print Assumptions ExplicitTranslationResources.translation_work_resources.
Print Assumptions ExplicitTranslationResources.all_resources.
Print Assumptions ExplicitTranslationResources.all_resources_supplied.
Print Assumptions ExplicitTranslationResources.all_resources_small.
