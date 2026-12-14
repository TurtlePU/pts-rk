(** Whole finite weak paths, on actual original checked certificates. The
    recursive mass bound is explicit; no supplied-tower comparison for this
    recurrence is asserted. In particular its radius depends on path length. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificatePacketMass CertificateClassifierBounds CertificateSpanPackets
  CertificateBetaMass CertificateHereditaryCache CertificateCacheCorrectness
  CertificateCachedWeakReduction PositiveNormalizationCertificates.
Import ListNotations.

Module CertificateCachedWeakPaths.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanPackets.CertificateSpanPackets
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateCachedWeakReduction.CertificateCachedWeakReduction
  PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Fixpoint run {n} (ws : list WCert) (t : Term nat n) : option (Term nat n) :=
  match ws with
  | [] => Some t
  | w::ws => match witness_target t w with Some u => run ws u | None => None end
  end.

Definition next_mass R M := M * beta_mass_bound R M.
Fixpoint path_mass k R M :=
  match k with 0 => M | S k => path_mass k (3*R) (next_mass R M) end.

Lemma next_mass_inflationary R M : M <= next_mass R M.
Proof.
  unfold next_mass; assert (1 <= beta_mass_bound R M).
  { unfold beta_mass_bound; cbn [Nat.pow]; nia. }
  nia.
Qed.
Lemma path_mass_inflationary k : forall R M, M <= path_mass k R M.
Proof.
  induction k; intros R M; cbn [path_mass]; [lia |].
  eapply Nat.le_trans; [apply next_mass_inflationary | apply IHk].
Qed.

Theorem path_cached ws : forall n (t v : Term nat n),
  run ws t = Some v -> forall G T (P : CertificateFor G t T) H R M,
  valid_environment G H -> cached (raw P) -> budget P R ->
  certificate_mass (raw P) <= M -> context_mass G <= M ->
  exists P' : CertificateFor G v T,
    cached (raw P') /\ budget P' (3^(length ws)*R) /\
    height (raw P')+2 <= 3^(length ws)*(height (raw P)+2) /\
    certificate_mass (raw P') <= path_mass (length ws) R M.
Proof.
  induction ws as [|w ws IH]; intros n t v ET G T P H R M HH HP HR HM HG.
  - cbn [run] in ET; inversion ET; subst v.
    exists P; cbn [length Nat.pow path_mass]; split; [exact HP |].
    split; [eapply budget_mono; [exact HR | lia] | split; lia].
  - cbn [run] in ET; destruct (witness_target t w) as [u|] eqn:EU; try discriminate.
    destruct (weak_cached w _ _ _ EU _ _ P H R M HH HP HR HM HG)
      as [Q [CQ [RQ [DQ MQ]]]].
    assert (MQ' : certificate_mass (raw Q) <= next_mass R M).
    { eapply Nat.le_trans; [exact MQ | unfold next_mass; apply Nat.mul_le_mono_r,HM]. }
    assert (GQ : context_mass G <= next_mass R M).
    { eapply Nat.le_trans; [exact HG | apply next_mass_inflationary]. }
    destruct (IH _ _ _ ET _ _ Q H (3*R) (next_mass R M) HH CQ RQ MQ' GQ)
      as [P' [CP [RP [DP MP]]]].
    exists P'; split; [exact CP | split].
    + replace (3^length(w::ws)*R) with (3^length ws*(3*R)) by (cbn [length Nat.pow]; nia).
      exact RP.
    + split; [|exact MP].
      eapply Nat.le_trans; [exact DP |].
      eapply Nat.le_trans with (m := 3^length ws*(3*(height (raw P)+2))).
      * apply Nat.mul_le_mono_l; lia.
      * cbn [length Nat.pow]; nia.
Qed.

Lemma run_append n (xs ys : list WCert) (t : Term nat n) :
  run (xs++ys) t = match run xs t with Some u => run ys u | None => None end.
Proof.
  revert t; induction xs as [|w xs IH]; intro t; cbn [run List.app]; [reflexivity |].
  destruct (witness_target t w); [apply IH | reflexivity].
Qed.

End CertificateCachedWeakPaths.
Print Assumptions CertificateCachedWeakPaths.path_cached.
Print Assumptions CertificateCachedWeakPaths.run_append.
