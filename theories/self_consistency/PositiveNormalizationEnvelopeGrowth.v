(** A lower estimate for the already defined COARSE numerical envelope.
    This is not a lower bound for an execution, a normalization certificate,
    or a native witness. In particular an excessive majorant cannot prove an
    impossibility result for the internal consistency target. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationExecutionEnvelope
  PositiveNormalizationEnvelopeOrder PositiveNormalizationSourceResourceBounds.

Module PositiveNormalizationEnvelopeGrowth.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
  PositiveNormalizationEnvelopeOrder.PositiveNormalizationEnvelopeOrder
  PositiveNormalizationSourceResourceBounds.PositiveNormalizationSourceResourceBounds.

Lemma primitive_double x : 2*x<=primitive_envelope x.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.
Lemma primitive_square x : x*x<=primitive_envelope x.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.

Lemma primitive_exponential k x : 1<=x ->
  2^k<=iterate primitive_envelope k x.
Proof.
 intro HX;induction k;cbn[iterate];[cbn;lia|].
 rewrite Nat.pow_succ_r'.
 pose proof(primitive_double(iterate primitive_envelope k x));nia.
Qed.
Lemma primitive_double_exponential k x : 2<=x ->
  2^(2^k)<=iterate primitive_envelope k x.
Proof.
 intro HX;induction k;cbn[iterate];[cbn;lia|].
 rewrite Nat.pow_succ_r'.
 replace (2*2^k) with (2^k+2^k) by lia.
 rewrite Nat.pow_add_r.
 pose proof(primitive_square(iterate primitive_envelope k x));nia.
Qed.

Lemma primitive_iteration_below_sub_step ap k x :
 iterate primitive_envelope k x<=iterate(sub_step ap)k x.
Proof.
 induction k;cbn[iterate];[lia|].
 eapply Nat.le_trans;[apply local_mono;exact IHk|apply sub_step_local].
Qed.
Lemma substitution_budget_exponential ap x : 1<=x ->
 2^x<=substitution_budget ap x.
Proof.
 intro HX;unfold substitution_budget.
 eapply Nat.le_trans with(m:=2^(2*x));[apply Nat.pow_le_mono_r;lia|].
 eapply Nat.le_trans with(m:=iterate primitive_envelope(2*x)x);
 [now apply primitive_exponential|apply primitive_iteration_below_sub_step].
Qed.
Lemma application_precise_callback sb k x :
 sb(iterate primitive_envelope(2*k)x)<=application_precise sb k x.
Proof.
 unfold application_precise.
 pose proof(iterate_inflation primitive_envelope local_inflation (2*k)
   (iterate primitive_envelope(2*k)x+sb(iterate primitive_envelope(2*k)x)));lia.
Qed.

Lemma application_one_exponential x : 1<=x ->
 2^x<=application_envelope 1 x.
Proof.
 intro HX;change(2^x<=application_precise(substitution_budget rejected_budget)x x).
 pose proof(iterate_inflation primitive_envelope local_inflation (2*x)x)as HP.
 eapply Nat.le_trans with(m:=2^(iterate primitive_envelope(2*x)x)).
 - apply Nat.pow_le_mono_r;lia.
 - eapply Nat.le_trans;[apply substitution_budget_exponential;lia|
     apply application_precise_callback].
Qed.
Lemma sub_step_one_exponential x : 1<=x ->
 2^x<=sub_step(application_envelope 1)x.
Proof.
 intro HX;unfold sub_step.
 pose proof(local_inflation x)as HP.
 pose proof(application_one_exponential(primitive_envelope x)ltac:(lia))as HA.
 pose proof(local_inflation
   (primitive_envelope x+application_envelope 1(primitive_envelope x)))as HF.
 assert(HE:2^x<=2^(primitive_envelope x))by(apply Nat.pow_le_mono_r;lia).
 lia.
Qed.
Lemma tower_positive k x : 1<=x -> 1<=tower k x.
Proof.
 intro HX;induction k;cbn[tower];[exact HX|].
 assert(2^tower k x<>0)by(apply Nat.pow_nonzero;lia);lia.
Qed.
Lemma sub_step_one_tower k x : 1<=x ->
 tower k x<=iterate(sub_step(application_envelope 1))k x.
Proof.
 intro HX;induction k;cbn[tower iterate];[lia|].
 pose proof(tower_positive k x HX)as HT.
 eapply Nat.le_trans with(m:=2^(iterate(sub_step(application_envelope 1))k x)).
 - apply Nat.pow_le_mono_r;lia.
 - apply sub_step_one_exponential;lia.
Qed.

Theorem substitution_one_tower x : 1<=x ->
 tower(2*x)x<=substitution_envelope 1 x.
Proof. intro HX;change(tower(2*x)x<=substitution_budget(application_envelope 1)x).
 unfold substitution_budget;now apply sub_step_one_tower. Qed.

Definition pre_cap x := iterate primitive_envelope(2*x)x.
Theorem pre_cap_double_exponential x : 2<=x ->
 2^(2^(2*x))<=pre_cap x.
Proof. unfold pre_cap;apply primitive_double_exponential. Qed.
Theorem application_two_tower x : 1<=x ->
 tower(2*pre_cap x)(pre_cap x)<=application_envelope 2 x.
Proof.
 intro HX;change(tower(2*pre_cap x)(pre_cap x)<=
   application_precise(substitution_envelope 1)x x).
 eapply Nat.le_trans;[apply substitution_one_tower|
   unfold pre_cap;apply application_precise_callback].
 unfold pre_cap;pose proof(iterate_inflation primitive_envelope local_inflation(2*x)x);lia.
Qed.
Theorem application_two_growth x : 2<=x ->
 2^(2^(2*x))<=pre_cap x /\
 tower(2*pre_cap x)(pre_cap x)<=application_envelope 2 x.
Proof. intro HX;split;[now apply pre_cap_double_exponential|apply application_two_tower;lia]. Qed.

Theorem application_two_below_source x : 1<=x ->
 application_envelope 2 x<=source_envelope x.
Proof.
 intro HX.
 eapply Nat.le_trans with(m:=application_envelope(2*x)(primitive_envelope x)).
 - apply application_envelope_domination;try lia;apply local_inflation.
 - eapply Nat.le_trans with(m:=source_budget(2*x)1 x).
   + change(application_envelope(2*x)(primitive_envelope x)<=
       primitive_envelope(primitive_envelope x+
         application_envelope(2*x)(primitive_envelope x))).
     pose proof(local_inflation(primitive_envelope x+
       application_envelope(2*x)(primitive_envelope x)));lia.
   + unfold source_envelope;apply source_budget_mono;lia.
Qed.
Theorem source_envelope_growth x : 2<=x ->
 2^(2^(2*x))<=pre_cap x /\
 tower(2*pre_cap x)(pre_cap x)<=source_envelope x.
Proof.
 intro HX;split;[now apply pre_cap_double_exponential|].
 eapply Nat.le_trans;[apply application_two_tower|apply application_two_below_source];lia.
Qed.

End PositiveNormalizationEnvelopeGrowth.
Print Assumptions PositiveNormalizationEnvelopeGrowth.substitution_one_tower.
Print Assumptions PositiveNormalizationEnvelopeGrowth.application_two_growth.
Print Assumptions PositiveNormalizationEnvelopeGrowth.source_envelope_growth.
