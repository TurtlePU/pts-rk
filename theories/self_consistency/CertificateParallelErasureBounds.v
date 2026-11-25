(** Structural size of the actual sequential trees obtained by erasing
    parallel witnesses. The retained span height is independent of this size.
    No bound for the complete typed-transport construction is asserted here. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateEqualityOperations CertificateEqualityMass CertificateConversionBounds
  CertificateParallelTraces CertificateParallelSpans CertificateParallelErasure.
Import ListNotations.

Module CertificateParallelErasureBounds.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateEqualityMass.CertificateEqualityMass
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces
  CertificateParallelSpans.CertificateParallelSpans
  CertificateParallelErasure.CertificateParallelErasure.
Import ListNotations.

Definition bound N := (2^N+4)^(4*N).

Lemma join_power C N a b x y : 2 <= C -> N+2 <= C ->
  1 <= a -> 1 <= b -> x <= C^a -> y <= C^b ->
  1+(N+2)*(x+y) <= C^(a+b+2).
Proof.
  intros HC HN HA HB HX HY.
  pose proof (powers_join C a b HC HA HB).
  pose proof (power_positive C (a+b) ltac:(lia)).
  eapply Nat.le_trans with (m := 1+C*C^(a+b)).
  - apply Nat.add_le_mono_l, Nat.mul_le_mono; lia.
  - rewrite (Nat.pow_add_r C (a+b) 2); cbn [Nat.pow]; nia.
Qed.
Lemma add_power C a b x y : 2 <= C -> 1 <= a -> 1 <= b ->
  x <= C^a -> y <= C^b -> 1+x+y <= C^(a+b+1).
Proof.
  intros HC HA HB HX HY.
  pose proof (powers_join C a b HC HA HB).
  pose proof (power_positive C (a+b) ltac:(lia)).
  rewrite Nat.pow_add_r, Nat.pow_1_r; nia.
Qed.

Lemma target_bound n (p : instruction n) N : nodes (source p) <= N ->
  nodes (target p) <= 2^N.
Proof.
  intro H; eapply Nat.le_trans; [apply parallel_nodes,instruction_sound |].
  apply Nat.pow_le_mono_r; lia.
Qed.

Lemma erase_source n (p : instruction n) : equality_source (erase p) = source p.
Proof. exact (proj1 (proj2 (erase_correct _ p))). Qed.
Lemma erase_target n (p : instruction n) : equality_target (erase p) = target p.
Proof. exact (proj2 (proj2 (erase_correct _ p))). Qed.

Theorem erase_mass n (p : instruction n) : forall N, nodes (source p) <= N ->
  equality_mass (erase p) <= (2^N+4)^(4*nodes (source p)).
Proof.
  induction p; intros N HN; cbn [source nodes] in HN |- *;
    cbn [erase]; set (C := 2^N+4).
  all: assert (HC : 4 <= C) by (unfold C; lia).
  all: pose proof (le_power_two N) as HN2.
  - cbn [equality_mass]; eapply Nat.le_trans with (m := C^1).
    + rewrite Nat.pow_1_r; unfold C; lia.
    + apply Nat.pow_le_mono_r; pose proof (nodes_positive t); lia.
  - specialize (IHp1 N ltac:(lia)); specialize (IHp2 N ltac:(lia)); fold C in IHp1,IHp2.
    eapply Nat.le_trans; [apply product_mass with (N := 2^N) |].
    + rewrite erase_source; lia.
    + rewrite erase_target; apply target_bound; lia.
    + eapply Nat.le_trans; [eapply join_power; try eassumption;
        try (unfold C; lia); pose proof (nodes_positive (source p1));
        pose proof (nodes_positive (source p2)); lia |].
      apply Nat.pow_le_mono_r; lia.
  - specialize (IHp1 N ltac:(lia)); specialize (IHp2 N ltac:(lia)); fold C in IHp1,IHp2.
    eapply Nat.le_trans; [apply lambda_mass with (N := 2^N) |].
    + rewrite erase_source; lia.
    + rewrite erase_target; apply target_bound; lia.
    + eapply Nat.le_trans; [eapply join_power; try eassumption;
        try (unfold C; lia); pose proof (nodes_positive (source p1));
        pose proof (nodes_positive (source p2)); lia |].
      apply Nat.pow_le_mono_r; lia.
  - specialize (IHp1 N ltac:(lia)); specialize (IHp2 N ltac:(lia)); fold C in IHp1,IHp2.
    eapply Nat.le_trans; [apply application_mass with (N := 2^N) |].
    + rewrite erase_source; lia.
    + rewrite erase_target; apply target_bound; lia.
    + eapply Nat.le_trans; [eapply join_power; try eassumption;
        try (unfold C; lia); pose proof (nodes_positive (source p1));
        pose proof (nodes_positive (source p2)); lia |].
      apply Nat.pow_le_mono_r; lia.
  - specialize (IHp1 N ltac:(lia)); specialize (IHp2 N ltac:(lia)); fold C in IHp1,IHp2.
    pose proof (nodes_positive (source p1)) as HP.
    pose proof (nodes_positive (source p2)) as HQ.
    assert (HA : equality_mass (Refl t) <= C^1).
    { cbn [equality_mass]; rewrite Nat.pow_1_r; unfold C; lia. }
    assert (HL : witnessed (eq_lambda (Refl t) (erase p1))
      (lam t (source p1)) (lam t (target p1))).
    { apply lambda_witnessed; [repeat split; reflexivity | apply erase_correct]. }
    assert (ML : equality_mass (eq_lambda (Refl t) (erase p1)) <=
      C^(1+4*nodes (source p1)+2)).
    { eapply Nat.le_trans; [apply lambda_mass with (N := 2^N) |].
      - rewrite erase_source; lia.
      - cbn [equality_target]; lia.
      - eapply join_power; try eassumption; unfold C; lia. }
    assert (MA : equality_mass (eq_application (eq_lambda (Refl t) (erase p1))
      (erase p2)) <= C^((1+4*nodes (source p1)+2)+4*nodes (source p2)+2)).
    { eapply Nat.le_trans; [apply application_mass with (N := 2^N) |].
      - rewrite erase_source; lia.
      - rewrite (proj2 (proj2 HL)).
        exact (target_bound _ (Lambda (Stay t) p1) N ltac:(cbn [source nodes]; lia)).
      - eapply join_power; try eassumption; unfold C; lia. }
    assert (MR : equality_mass (Reduce (Contract t (target p1) (target p2))) <= C^2).
    { pose proof (target_bound _ p1 N ltac:(lia));
        pose proof (target_bound _ p2 N ltac:(lia)).
      cbn [equality_mass step_mass Nat.pow]; unfold C; nia. }
    eapply Nat.le_trans;
      [exact (add_power C ((1+4*nodes (source p1)+2)+4*nodes (source p2)+2) 2 _ _ ltac:(lia) ltac:(lia) ltac:(lia) MA MR) |].
    apply Nat.pow_le_mono_r; lia.
Qed.

Lemma bound_monotone N M : N <= M -> bound N <= bound M.
Proof.
  intro H; unfold bound; apply Nat.pow_le_mono; try lia.
  apply Nat.add_le_mono_r, Nat.pow_le_mono_r; lia.
Qed.
Lemma bound_seed N : 1 <= N -> N+1 <= bound N.
Proof.
  intro H; pose proof (le_power_two N).
  eapply Nat.le_trans with (m := (2^N+4)^1); [rewrite Nat.pow_1_r; lia |].
  unfold bound; apply Nat.pow_le_mono_r; lia.
Qed.
Corollary erase_bound n (p : instruction n) N : nodes (source p) <= N ->
  equality_mass (erase p) <= bound N.
Proof.
  intro H; eapply Nat.le_trans; [apply erase_mass; exact H |].
  unfold bound; apply Nat.pow_le_mono_r; lia.
Qed.

Theorem trace_mass n (ps : list (instruction n)) : forall t N,
  1 <= N -> nodes t <= N ->
  (forall p, In p ps -> nodes (source p) <= N /\ nodes (target p) <= N) ->
  equality_mass (erase_trace t ps) <= (length ps+1)*(bound N+1).
Proof.
  induction ps as [|p ps IH]; intros t N HN HT HP; cbn [erase_trace equality_mass length].
  - pose proof (bound_seed N HN); lia.
  - destruct (HP p (or_introl eq_refl)) as [HS HU].
    specialize (IH (target p) N HN HU ltac:(intros q HQ; apply HP; right; exact HQ)).
    pose proof (erase_bound _ p N HS); nia.
Qed.

Theorem run_envelope n (ps : list (instruction n)) : forall t u,
  run ps t = Some u -> forall p, In p ps ->
  nodes (source p) <= tower (length ps) (nodes t) /\
  nodes (target p) <= tower (length ps) (nodes t).
Proof.
  induction ps as [|q ps IH]; intros t u HR p HP; [contradiction |].
  cbn [run] in HR; destruct (term_eqb t (source q)) eqn:E; [|discriminate].
  apply term_eqb_correct in E; subst t.
  assert (HB : tower (length ps) (nodes (target q)) <=
    tower (S (length ps)) (nodes (source q))).
  { rewrite <- tower_step; apply tower_monotone,parallel_nodes,instruction_sound. }
  destruct HP as [->|HP]; cbn [length].
  - pose proof (tower_input (S (length ps)) (nodes (source p))).
    pose proof (tower_input (length ps) (nodes (target p))); split; lia.
  - specialize (IH _ _ HR _ HP); destruct IH; split; lia.
Qed.

Theorem path_bounded_witness n k (t u : Term nat n) : path k t u ->
  exists e, witnessed e t u /\
    equality_mass e <= (k+1)*(bound (tower k (nodes t))+1).
Proof.
  intro H; destruct (path_trace _ _ _ _ H) as [ps [HL [HR HW]]].
  exists (erase_trace t ps); split; [apply erase_trace_correct,HR |].
  rewrite <- HL; apply trace_mass.
  - pose proof (nodes_positive t); pose proof (tower_input (length ps) (nodes t)); lia.
  - apply tower_input.
  - intros p HP; exact (run_envelope _ ps _ _ HR p HP).
Qed.

Theorem span_bounded_witness n k (t u : Term nat n) : span k t u ->
  exists e, witnessed e t u /\
    equality_mass e <= 2+(k+1)*(bound (tower k (nodes t))+1)+
      (k+1)*(bound (tower k (nodes u))+1).
Proof.
  intros [v [HT HU]].
  destruct (path_bounded_witness _ _ _ _ HT) as [e [HE ME]],
    (path_bounded_witness _ _ _ _ HU) as [f [HF MF]].
  exists (Transitivity e (Symmetry f)); split.
  - eapply trans_witnessed; [exact HE | apply symmetry_witnessed,HF].
  - cbn [equality_mass]; lia.
Qed.

End CertificateParallelErasureBounds.
Print Assumptions CertificateParallelErasureBounds.erase_mass.
Print Assumptions CertificateParallelErasureBounds.trace_mass.
Print Assumptions CertificateParallelErasureBounds.span_bounded_witness.
