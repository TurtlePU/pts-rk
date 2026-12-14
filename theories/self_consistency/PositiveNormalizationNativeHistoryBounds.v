(** Recover unary original-term bounds from the literal fields in an actual
    execution history.  The resulting cap is independent of checking success;
    it is intended to bound native auxiliary witnesses, not machine runtime. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith NArith.Nnat PArith.Pnat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds PositiveNormalizationExecution
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope.
Import ListNotations.
Module PositiveNormalizationNativeHistoryBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope.

Lemma two_power_positive r : 1<=2^r.
Proof. induction r;cbn[Nat.pow];lia. Qed.
Lemma two_power_large r : r<=2^r.
Proof. induction r;cbn[Nat.pow];[lia|pose proof(two_power_positive r);lia]. Qed.
Lemma positive_value_encoded p : Pos.to_nat p<=2^code_size(encode_positive p).
Proof.
  induction p;cbn[encode_positive code_size];rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;
    cbn[Nat.add Nat.pow];try solve[change(1<=2);lia];
    pose proof(two_power_positive(code_size(encode_positive p)));nia.
Qed.
Lemma natural_value_encoded i : i<=2^code_size(encode_nat i).
Proof.
  unfold encode_nat;pose proof(Nat2N.id i)as E;destruct(N.of_nat i)as[|p].
  - cbn[N.to_nat code_size Nat.pow]in *;lia.
  - pose proof(positive_value_encoded p);change(Pos.to_nat p=i)in E;lia.
Qed.
Theorem original_encoding_from_code n(t:Term nat n) :
  encodingSize t<=2^code_size(encode_term t).
Proof.
  induction t as[n r|n A IHA B IHB|n i|n A IHA B IHB|n A IHA B IHB];
    cbn[encodingSize encode_term code_size Nat.add Nat.pow].
  - pose proof(natural_value_encoded r);pose proof(two_power_positive(code_size(encode_nat r)));nia.
  - rewrite Nat.pow_add_r;pose proof(two_power_positive(code_size(encode_term A)));
    pose proof(two_power_positive(code_size(encode_term B)));nia.
  - pose proof(natural_value_encoded(fin_number i));pose proof(fin_number_indexSize n i).
    pose proof(two_power_positive(code_size(encode_nat(fin_number i))));nia.
  - rewrite Nat.pow_add_r;pose proof(two_power_positive(code_size(encode_term A)));
    pose proof(two_power_positive(code_size(encode_term B)));nia.
  - rewrite Nat.pow_add_r;pose proof(two_power_positive(code_size(encode_term A)));
    pose proof(two_power_positive(code_size(encode_term B)));nia.
Qed.

Definition input_volume stage m n t d u du :=
  code_size(encode_nat stage)+code_size(encode_nat m)+code_size(encode_nat n)+
  code_size t+code_size d+code_size u+code_size du.
Lemma record_input_peak A kind stage m n t d u du out extra(result:option A)charge cs :
  input_volume stage m n t d u du<=
  field_peak(wrap kind(fields stage m n t d u du out extra)result charge cs).
Proof.
  unfold field_peak,wrap;cbn[execution history_peak].
  eapply Nat.le_trans;[|apply Nat.le_max_l].
  unfold input_volume,fields,fields_volume;cbn[List.app fold_right];lia.
Qed.
Theorem inputs_from_fields stage m n(t:Term nat(S m+n))d(u:Term nat n)du R :
  input_volume stage m n(encode_term t)d(encode_term u)du<=R ->
  inputs_bounded 0 m n(encodingSize t)(code_size d)(encodingSize u)(code_size du)(2^R).
Proof.
  intro H;unfold input_volume in H.
  pose proof(natural_value_encoded m);pose proof(natural_value_encoded n).
  pose proof(original_encoding_from_code _ t);pose proof(original_encoding_from_code _ u).
  assert(HM:2^code_size(encode_nat m)<=2^R)by(apply Nat.pow_le_mono_r;lia).
  assert(HN:2^code_size(encode_nat n)<=2^R)by(apply Nat.pow_le_mono_r;lia).
  assert(HT:2^code_size(encode_term t)<=2^R)by(apply Nat.pow_le_mono_r;lia).
  assert(HU:2^code_size(encode_term u)<=2^R)by(apply Nat.pow_le_mono_r;lia).
  pose proof(two_power_positive R);pose proof(two_power_large R).
  unfold inputs_bounded;repeat split;lia.
Qed.

Ltac root_record := unfold normal_record,atomic_record,step_record;apply record_input_peak.
Theorem sub_runs_input_peak stage ap :
 (forall d m n t u du,input_volume stage m n(encode_term t)(encodeN d)(encode_term u)(encodeN du)<=
   field_peak(@subN_run_with stage ap d m n t u du)) /\
 (forall d m n t u du,input_volume stage m n(encode_term t)(encodeA d)(encode_term u)(encodeN du)<=
   field_peak(@subA_run_with stage ap d m n t u du)) /\
 (forall d m n t u du,input_volume stage m n(encode_term t)(encodeW d)(encode_term u)(encodeN du)<=
   field_peak(@subW_run_with stage ap d m n t u du)).
Proof.
  apply certificates_induction.
  - intros;cbn[subN_run_with];root_record.
  - intros da IHA db IHB m n t u du;destruct t;cbn[subN_run_with];root_record.
  - intros w IHW q IHQ m n t u du;cbn[subN_run_with].
    destruct(witness_target_costed t w)as[[v|]c];root_record.
  - intros m n t u du;destruct t;cbn[subA_run_with];root_record.
  - intros m n t u du;destruct t;cbn[subA_run_with];root_record.
  - intros da IHA db IHB m n t u du;destruct t;cbn[subA_run_with];root_record.
  - intros df IHF dx IHX m n t u du;destruct t;cbn[subA_run_with];try root_record.
    destruct(outcome(subA_run_with stage ap df t1 u du))as[[a|q]|];
    destruct(outcome(subN_run_with stage ap dx t2 u du))as[qx|];try root_record.
    destruct(subst_at_costed m n t1 u), (subst_at_costed m n t2 u);root_record.
  - intros da IHA dx IHX m n t u du;destruct t;cbn[subW_run_with];try root_record.
    destruct t1;root_record.
  - intros w IH m n t u du;destruct t;cbn[subW_run_with];root_record.
Qed.

Lemma history_child_peak kind fs cs h : In h cs ->
  history_peak h<=history_peak(Call kind fs cs).
Proof.
  intro H;change(history_peak h<=Nat.max(fields_volume fs)
    (fold_right(fun c z=>Nat.max(history_peak c)z)0 cs)).
  eapply Nat.le_trans;[|apply Nat.le_max_r].
  induction cs as[|c cs IH];cbn[In]in H;[contradiction|].
  cbn[fold_right];destruct H as[<-|H];[apply Nat.le_max_l|].
  eapply Nat.le_trans;[now apply IH|apply Nat.le_max_r].
Qed.
Theorem wrap_child_peak A B kind fs(out:option A)charge cs(r:run B)R :
  In(child r)cs ->field_peak(wrap kind fs out charge cs)<=R ->field_peak r<=R.
Proof.
  intros HI HR;eapply Nat.le_trans;[|exact HR].
  unfold field_peak,wrap;cbn[execution];apply history_child_peak.
  change(In(fst(child r))(map fst cs));now apply in_map.
Qed.

End PositiveNormalizationNativeHistoryBounds.
Print Assumptions PositiveNormalizationNativeHistoryBounds.original_encoding_from_code.
Print Assumptions PositiveNormalizationNativeHistoryBounds.inputs_from_fields.
Print Assumptions PositiveNormalizationNativeHistoryBounds.sub_runs_input_peak.
