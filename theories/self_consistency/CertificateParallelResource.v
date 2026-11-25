(** One common elementary envelope for a parallel transport. Recursive
    premises use the original input bound; expanded outputs are not fed back
    into the height of the equality-witness tower within this step. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import CertificateConversionBounds
  CertificateParallelTraces CertificateParallelSpans CertificateBetaMass.

Module CertificateParallelResource.
Import CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces
  CertificateParallelSpans.CertificateParallelSpans CertificateBetaMass.CertificateBetaMass.

Definition field_bound M := (2^M+M+64)^4.
Definition equality_bound R M := span_mass_bound (R+1) (field_bound M).
Definition coefficient R M := (field_bound M+equality_bound R M+64)^4.
Fixpoint mass_envelope k C :=
  match k with 0 => C | S k => (mass_envelope k C+1)^4 end.

Lemma field_bounds M :
  1 <= field_bound M /\ M <= field_bound M /\ M^2 <= field_bound M /\
  2^M <= field_bound M /\ M^2*2^M <= field_bound M.
Proof.
  unfold field_bound; set (Z := 2^M+M+64).
  assert (HM : M <= Z) by (unfold Z; lia).
  assert (HE : 2^M <= Z) by (unfold Z; lia).
  assert (HZ : 64 <= Z) by (unfold Z; lia).
  assert (HMM : M^2 <= Z^2) by (apply Nat.pow_le_mono_l,HM).
  assert (HME : M^2*2^M <= Z^2*Z) by (apply Nat.mul_le_mono; assumption).
  cbn [Nat.pow] in HMM,HME |- *; nia.
Qed.

Lemma coefficient_bound R M :
  64*(field_bound M+equality_bound R M+1) <= coefficient R M.
Proof. unfold coefficient; set (x := field_bound M+equality_bound R M); cbn [Nat.pow]; nia. Qed.

Lemma field_pair_bound M : 1+2^M+M^2 <= field_bound M.
Proof.
  unfold field_bound; set (Z := 2^M+M+64).
  assert (HM : M <= Z) by (unfold Z; lia).
  assert (HE : 2^M <= Z) by (unfold Z; lia).
  assert (HZ : 64 <= Z) by (unfold Z; lia).
  assert (HMM : M^2 <= Z^2) by (apply Nat.pow_le_mono_l,HM).
  cbn [Nat.pow] in HMM |- *; nia.
Qed.

Lemma envelope_inflation k C : C <= mass_envelope k C.
Proof.
  induction k; cbn [mass_envelope]; [lia |].
  eapply Nat.le_trans; [exact IHk | cbn [Nat.pow]; nia].
Qed.
Lemma envelope_step k C : mass_envelope k C <= mass_envelope (S k) C.
Proof. cbn [mass_envelope Nat.pow]; nia. Qed.
Lemma envelope_mono k l C : k <= l -> mass_envelope k C <= mass_envelope l C.
Proof. intro H; induction H; [lia | eapply Nat.le_trans; [exact IHle | apply envelope_step]]. Qed.

Lemma binder_overhead X C a b : a <= X -> b <= X -> C <= X ->
  a*(a+C)+b+C <= (X+1)^4.
Proof.
  intros HA HB HC.
  assert (H : a*(a+C) <= X*(2*X)) by (apply Nat.mul_le_mono; lia).
  cbn [Nat.pow]; nia.
Qed.
Lemma substitution_overhead X C B a b :
  a <= X -> b <= X -> C <= X -> B <= C ->
  a*(b+2*C+(B+1)*a)+C <= (X+1)^4.
Proof.
  intros HA HB HC HD.
  assert (H1 : (B+1)*a <= (X+1)*X) by (apply Nat.mul_le_mono; lia).
  assert (H2 : a*(b+2*C+(B+1)*a) <= X*(3*X+(X+1)*X))
    by (apply Nat.mul_le_mono; lia).
  cbn [Nat.pow]; nia.
Qed.
Lemma sum_overhead X C a b : a <= X -> b <= X -> C <= X ->
  a+b+C <= (X+1)^4.
Proof. intros; cbn [Nat.pow]; nia. Qed.

Lemma binder_envelope k l C a b :
  a <= mass_envelope k C -> b <= mass_envelope l C ->
  a*(a+C)+b+C <= mass_envelope (S (k+l)) C.
Proof.
  intros HA HB; cbn [mass_envelope].
  apply binder_overhead.
  - eapply Nat.le_trans; [exact HA | apply envelope_mono; lia].
  - eapply Nat.le_trans; [exact HB | apply envelope_mono; lia].
  - apply envelope_inflation.
Qed.
Lemma substitution_envelope k l C B a b :
  a <= mass_envelope k C -> b <= mass_envelope l C -> B <= C ->
  a*(b+2*C+(B+1)*a)+C <= mass_envelope (S (k+l)) C.
Proof.
  intros HA HB HBC; cbn [mass_envelope].
  apply substitution_overhead.
  - eapply Nat.le_trans; [exact HA | apply envelope_mono; lia].
  - eapply Nat.le_trans; [exact HB | apply envelope_mono; lia].
  - apply envelope_inflation.
  - exact HBC.
Qed.
Lemma sum_envelope k l C a b :
  a <= mass_envelope k C -> b <= mass_envelope l C ->
  a+b+C <= mass_envelope (S (k+l)) C.
Proof.
  intros HA HB; cbn [mass_envelope].
  apply sum_overhead.
  - eapply Nat.le_trans; [exact HA | apply envelope_mono; lia].
  - eapply Nat.le_trans; [exact HB | apply envelope_mono; lia].
  - apply envelope_inflation.
Qed.

Lemma instruction_span n (s : instruction n) : span 1 (source s) (target s).
Proof.
  exists (target s); split; [econstructor; [apply instruction_sound | constructor] | apply path_reflexive].
Qed.
Lemma instruction_fields n (s : instruction n) M : nodes (source s) <= M ->
  nodes (target s) <= 2^M.
Proof.
  intro H; eapply Nat.le_trans; [apply parallel_nodes,instruction_sound |].
  apply Nat.pow_le_mono_r; lia.
Qed.
Lemma weight_positive n (s : instruction n) : 1 <= weight s.
Proof. destruct s; cbn [weight]; lia. Qed.

End CertificateParallelResource.
Print Assumptions CertificateParallelResource.field_bounds.
Print Assumptions CertificateParallelResource.coefficient_bound.
Print Assumptions CertificateParallelResource.envelope_mono.
Print Assumptions CertificateParallelResource.substitution_overhead.
