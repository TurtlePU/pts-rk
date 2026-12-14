(** The finite payload layer survives the literal conversion-peeling views.
    Cache and quantitative assertions refer to the same returned packets. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificatePackets CertificateInversion CertificateSpanBudget CertificateParallelSpans
  CertificateClassifierBounds CertificateMass CertificateSpanPackets CertificateHereditaryCache CertificateCacheViews CertificatePayloadCache.

Module CertificatePayloadViews.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateInversion.CertificateInversion CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelSpans.CertificateParallelSpans CertificateClassifierBounds.CertificateClassifierBounds
  CertificateMass.CertificateMass CertificateSpanPackets.CertificateSpanPackets
  CertificateHereditaryCache.CertificateHereditaryCache CertificatePayloadCache.CertificatePayloadCache.

Lemma peeled_payloads n (p : Certificate n) : payloads p -> payloads (fst (peel p)).
Proof.
  induction p; cbn [peel fst payloads]; try tauto.
  destruct (peel p1) as [q link']; cbn [fst] in IHp1 |- *; tauto.
Qed.

Theorem product_ready_view n G A B T (P : @CertificateFor n G (Π A B) T) R :
  core (raw P) -> payloads (raw P) -> budget P R -> exists a b (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) B (𝓤 b)) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\
    span k (𝓤 (Nat.max (S a) b)) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    certificate_mass (raw PA) + certificate_mass (raw PB) <= certificate_mass (raw P) /\
    ready (raw PA) /\ ready (raw PB).
Proof.
  intros HCache HPayload HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (CertificateCacheViews.peeled_core _ (raw P) HCache) as HCore.
  pose proof (peeled_payloads _ (raw P) HPayload) as HStored.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_mass _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore,HStored.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,n1, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [payloads] in HStored; destruct HStored as [HStoredLeft HStoredRight].
  cbn [supported] in HB; destruct HB as [HBA HBB]; unfold ready; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height certificate_mass] in HDP,HMP; lia.
Qed.

Theorem lambda_ready_view n G A t T (P : @CertificateFor n G (lam A t) T) R :
  core (raw P) -> payloads (raw P) -> budget P R -> exists a B (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) t B) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\ span k (Π A B) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    certificate_mass (raw PA) + certificate_mass (raw PB) <= certificate_mass (raw P) /\
    ready (raw PA) /\ ready (raw PB).
Proof.
  intros HCache HPayload HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (CertificateCacheViews.peeled_core _ (raw P) HCache) as HCore.
  pose proof (peeled_payloads _ (raw P) HPayload) as HStored.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_mass _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore,HStored.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA Et; subst t0 t1.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,t2, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [payloads] in HStored; destruct HStored as [HStoredLeft HStoredRight].
  cbn [supported] in HB; destruct HB as [HBA HBB]; unfold ready; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height certificate_mass] in HDP,HMP; lia.
Qed.

Theorem application_ready_view n G f u T (P : @CertificateFor n G (app f u) T) R :
  core (raw P) -> payloads (raw P) -> budget P R -> exists A B (PF : CertificateFor G f (Π A B))
    (PU : CertificateFor G u A) k,
    k <= R /\ budget PF (R-k) /\ budget PU (R-k) /\ span k (B ◁ u) T /\
    height (raw PF) < height (raw P) /\ height (raw PU) < height (raw P) /\
    certificate_mass (raw PF) + certificate_mass (raw PU) <= certificate_mass (raw P) /\
    ready (raw PF) /\ ready (raw PU).
Proof.
  intros HCache HPayload HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (CertificateCacheViews.peeled_core _ (raw P) HCache) as HCore.
  pose proof (peeled_payloads _ (raw P) HPayload) as HStored.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_mass _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore,HStored.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as Ef Eu; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HF HU] MF] MU]; apply matchesb_correct in MF,MU.
  exists t1,t2, {| raw := q1; raw_checked := conj HF MF |},
    {| raw := q2; raw_checked := conj HU MU |}, k.
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [payloads] in HStored; destruct HStored as [HStoredLeft HStoredRight].
  cbn [supported] in HB; destruct HB as [HF' HU']; unfold ready; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height certificate_mass] in HDP,HMP; lia.
Qed.

End CertificatePayloadViews.
Print Assumptions CertificatePayloadViews.product_ready_view.
Print Assumptions CertificatePayloadViews.lambda_ready_view.
Print Assumptions CertificatePayloadViews.application_ready_view.
