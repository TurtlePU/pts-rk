(** A depth allowance for beta calls can be obtained from the height of
    the instantiated input. Structural calls retain the allowance and
    each beta edge spends one unit. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NormalFormPartialCalls
  NormalFormWorkerWork NormalFormWorkCarrier PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateSubjectBounds.

Module NormalFormProfileFuel.
Import NormalFormPartialCalls.NormalFormPartialCalls
  NormalFormWorkerWork.NormalFormWorkerWork NormalFormWorkCarrier.NormalFormWorkCarrier
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Definition fuel (c : call) := match c with Replace r _ _ | Apply r _ _ => r end.

Lemma child_remaining c d M :
  calls c d -> input_profile (fuel c) M c -> input_profile (fuel d) M d.
Proof.
  intro edge. pose proof (child_profile c d (fuel c) M edge) as same.
  destruct edge; try exact same.
  cbn [fuel input_profile]. intro HP.
  eapply profile_step; [exact HP | apply step_beta].
Qed.

Lemma partial_remaining c d M :
  RTC calls c d -> input_profile (fuel c) M c -> input_profile (fuel d) M d.
Proof.
  intro path; induction path; [auto | intro HP; apply IHpath; eapply child_remaining; eassumption].
Qed.

Definition phase M (c : call) := match c with
  | Replace r t _ => replacement_phase M r _ t
  | Apply r _ _ => application_phase M r
  end.

Lemma child_phase c d H M : calls c d -> input_profile H M c -> phase M d < phase M c.
Proof.
  intro edge; destruct edge; cbn [phase]; unfold replacement_phase, application_phase; intro HP.
  - destruct kind; cbn [bind nodes]; lia.
  - destruct kind; cbn [bind nodes]; lia.
  - cbn [nodes]; lia.
  - cbn [nodes]; lia.
  - cbn [nodes]; lia.
  - pose proof (profile_nodes _ _ _ _ HP) as bound. cbn [nodes] in bound; cbn [Nat.mul]; lia.
Qed.

Inductive path_length : nat -> call -> call -> Prop :=
| path_zero c : path_length 0 c c
| path_next j c d e : calls c d -> path_length j d e -> path_length (S j) c e.

Theorem partial_depth j c d H M :
  path_length j c d -> input_profile H M c -> j + phase M d <= phase M c.
Proof.
  intro path; induction path; intro HP; [lia|].
  pose proof (child_phase _ _ _ _ H0 HP).
  specialize (IHpath (child_profile _ _ _ _ H0 HP)); lia.
Qed.

Definition subject_nodes (c : call) := match c with
  | Replace _ t _ => nodes t
  | Apply _ f u => nodes (app f u)
  end.

Theorem partial_subject c d H M :
  RTC calls c d -> input_profile H M c -> subject_nodes d <= M.
Proof.
  intros path HP. pose proof (partial_profile _ _ _ _ path HP) as HD.
  destruct d; cbn [subject_nodes input_profile] in *.
  - eapply Nat.le_trans;
      [apply PositiveNormalizationCertificateSubjectBounds.PositiveNormalizationCertificateSubjectBounds.nodes_replace_inflation |
       exact (profile_nodes _ _ _ _ HD)].
  - exact (profile_nodes _ _ _ _ HD).
Qed.

Lemma fuel_nonincreasing c d : RTC calls c d -> fuel d <= fuel c.
Proof.
  intro path; induction path; [reflexivity|].
  eapply Nat.le_trans; [exact IHpath|]. destruct H; cbn [fuel]; lia.
Qed.

Definition costed c w := match c with
  | Replace r t sigma => exists v, ReplaceWork r _ _ t sigma v w
  | Apply r f u => exists v, ApplyWork r _ f u v w
  end.

Theorem work_ceiling c w H M : input_profile H M c -> costed c w -> fuel c <= M -> w <= ceiling M.
Proof.
  intros HP. pose proof (partial_subject c c H M (rtc_refl _ _) HP) as size.
  destruct c; intros [v run] rank.
  - eapply replacement_ceiling; [exact rank|exact size|exact (proj1 profiled_bodies _ _ _ _ _ _ _ run H M HP)].
  - eapply application_ceiling; [exact rank|exact (proj2 profiled_bodies _ _ _ _ _ _ run H M HP)].
Qed.

Theorem profile_success c M : input_profile (fuel c) M c -> succeeds c.
Proof.
  intro HP. apply success_without_exhaustion. intros [n [A [b [u path]]]].
  pose proof (partial_remaining _ _ _ path HP) as zero.
  change (Profile (app (lam A b) u) 0 M) in zero.
  exact (Nat.nle_succ_diag_l 0 (profile_step_positive _ _ _ _ _ zero (step_beta nat n A b u))).
Qed.

Theorem replacement_total r k n (t : Term nat k) (sigma : Fin k -> Term nat n) H M :
  Profile (replace sigma t) H M -> H <= r ->
  exists v w, ReplaceWork r k n t sigma v w /\
    w <= 4 ^ replacement_phase M r k t /\ nodes v <= M.
Proof.
  intros HP budget.
  assert (HR : Profile (replace sigma t) r M) by (eapply profile_mono; eauto).
  destruct (profile_success (Replace r t sigma) M HR) as [v [w work]].
  exists v,w; split; [exact work|]. split.
  - exact (replacement_work_bound _ _ _ _ _ _ _ _ _ work HP).
  - apply (profile_nodes _ _ H M).
    exact (reduct_profile _ _ _ _ _ (proj1 work_reduces _ _ _ _ _ _ _ work) HP).
Qed.

Theorem application_total r n (f u : Term nat n) H M :
  Profile (app f u) H M -> H <= r ->
  exists v w, ApplyWork r n f u v w /\
    w <= 4 ^ application_phase M r /\ nodes v <= M.
Proof.
  intros HP budget.
  assert (HR : Profile (app f u) r M) by (eapply profile_mono; eauto).
  destruct (profile_success (Apply r f u) M HR) as [v [w work]].
  exists v,w; split; [exact work|]. split.
  - apply (proj2 (bounded_work M) _ _ _ _ _ _ work).
    exact (proj2 profiled_bodies _ _ _ _ _ _ work H M HP).
  - apply (profile_nodes _ _ H M).
    exact (reduct_profile _ _ _ _ _ (proj2 work_reduces _ _ _ _ _ _ work) HP).
Qed.
End NormalFormProfileFuel.

Print Assumptions NormalFormProfileFuel.partial_remaining.
Print Assumptions NormalFormProfileFuel.partial_depth.
Print Assumptions NormalFormProfileFuel.partial_subject.
Print Assumptions NormalFormProfileFuel.work_ceiling.
Print Assumptions NormalFormProfileFuel.profile_success.
Print Assumptions NormalFormProfileFuel.replacement_total.
Print Assumptions NormalFormProfileFuel.application_total.
