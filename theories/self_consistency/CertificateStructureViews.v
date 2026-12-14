(** The original conversion-peeling views and cached classifier retain
    typing-structure bounds on the SAME returned original packets. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificatePackets CertificateInversion CertificateSpanBudget CertificateParallelSpans
  CertificateClassifierBounds CertificateMass CertificateSpanPackets CertificateHereditaryCache
  CertificateStructureMass CertificateCacheCorrectness CertificateClassifierErasure CertificateStructureRanks CertificateRankBounds.

Module CertificateStructureViews.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateInversion.CertificateInversion CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelSpans.CertificateParallelSpans CertificateClassifierBounds.CertificateClassifierBounds
  CertificateMass.CertificateMass CertificateSpanPackets.CertificateSpanPackets
  CertificateHereditaryCache.CertificateHereditaryCache
  CertificateStructureMass.CertificateStructureMass
  CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateStructureRanks.CertificateStructureRanks CertificateRankBounds.CertificateRankBounds.

Lemma peel_structure n (p : Certificate n) :
  structure_mass (fst (peel p)) <= structure_mass p.
Proof.
  induction p; cbn [peel]; try solve [cbn [fst]; lia].
  destruct (peel p1) as [q link]; cbn [fst structure_mass] in *; lia.
Qed.

Lemma cached_classifier_structure n (p : Certificate n) G H :
  cached p -> structure_mass (snd (execute p G H)) < structure_mass p.
Proof. destruct p; cbn [cached execute snd structure_mass]; try tauto; lia. Qed.

Lemma peeled_core n (p : Certificate n) : core p -> core (fst (peel p)).
Proof.
  induction p; cbn [peel fst core]; try tauto.
  destruct (peel p1) as [q link']; cbn [fst] in IHp1 |- *; exact IHp1.
Qed.

Theorem product_cached_view n G A B T (P : @CertificateFor n G (Π A B) T) R :
  core (raw P) -> budget P R -> exists a b (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) B (𝓤 b)) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\
    span k (𝓤 (Nat.max (S a) b)) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    structure_mass (raw PA) + structure_mass (raw PB) <= structure_mass (raw P) /\
    cached (raw PA) /\ cached (raw PB).
Proof.
  intros HCache HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peeled_core _ (raw P) HCache) as HCore.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_structure _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,n1, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [supported] in HB; destruct HB as [HBA HBB]; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height structure_mass] in HDP,HMP; lia.
Qed.

Theorem lambda_cached_view n G A t T (P : @CertificateFor n G (lam A t) T) R :
  core (raw P) -> budget P R -> exists a B (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) t B) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\ span k (Π A B) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    structure_mass (raw PA) + structure_mass (raw PB) <= structure_mass (raw P) /\
    cached (raw PA) /\ cached (raw PB).
Proof.
  intros HCache HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peeled_core _ (raw P) HCache) as HCore.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_structure _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA Et; subst t0 t1.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,t2, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [supported] in HB; destruct HB as [HBA HBB]; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height structure_mass] in HDP,HMP; lia.
Qed.

Theorem application_cached_view n G f u T (P : @CertificateFor n G (app f u) T) R :
  core (raw P) -> budget P R -> exists A B (PF : CertificateFor G f (Π A B))
    (PU : CertificateFor G u A) k,
    k <= R /\ budget PF (R-k) /\ budget PU (R-k) /\ span k (B ◁ u) T /\
    height (raw PF) < height (raw P) /\ height (raw PU) < height (raw P) /\
    structure_mass (raw PF) + structure_mass (raw PU) <= structure_mass (raw P) /\
    cached (raw PF) /\ cached (raw PU).
Proof.
  intros HCache HR; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peeled_core _ (raw P) HCache) as HCore.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_structure _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as Ef Eu; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HF HU] MF] MU]; apply matchesb_correct in MF,MU.
  exists t1,t2, {| raw := q1; raw_checked := conj HF MF |},
    {| raw := q2; raw_checked := conj HU MU |}, k.
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [supported] in HB; destruct HB as [HF' HU']; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height structure_mass] in HDP,HMP; lia.
Qed.

Theorem available_classifier n G t T (P : @CertificateFor n G t T) H R :
  valid_environment G H -> cached (raw P) -> budget P R ->
  exists r (PC : CertificateFor G T (𝓤 r)),
    budget PC R /\ height (raw PC) < height (raw P) /\
    structure_mass (raw PC) < structure_mass (raw P) /\
    forall K J, execute (raw P) K J = (r,raw PC).
Proof.
  intros HH HP HR.
  pose proof (execution_classifier _ (raw P) G H (proj1 (raw_checked P)) HH) as HC.
  rewrite (proj2 (proj2 (raw_checked P))) in HC.
  pose proof (cached_classifier_support _ (raw P) G H R HP HR) as HS.
  pose proof (cached_classifier_height _ (raw P) G H HP) as HD.
  pose proof (cached_classifier_structure _ (raw P) G H HP) as HM.
  destruct (execute (raw P) G H) as [r q] eqn:E; cbn [fst snd] in HC,HS,HD,HM.
  exists r, {| raw := q; raw_checked := HC |}; repeat split; try assumption.
  intros K V; rewrite <- (cached_environment_independent _ (raw P) G H K V HP); exact E.
Qed.

Lemma peel_rank n (p : Certificate n) : transport_rank (fst (peel p))<=transport_rank p.
Proof.
  induction p; cbn [peel]; try solve [cbn [fst]; lia].
  destruct (peel p1) as [q link]; cbn [fst transport_rank maximum List.fold_right] in *; lia.
Qed.
Lemma cached_classifier_rank n (p : Certificate n) G H J :
  cached p -> transport_rank p<=J ->
  fst (execute p G H)<=J /\ transport_rank (snd (execute p G H))<=J.
Proof.
  destruct p; cbn [cached execute fst snd transport_rank maximum List.fold_right];
    try tauto; intros; split; lia.
Qed.

Theorem product_graded_view_exact n G A B T (P : @CertificateFor n G (Π A B) T) R J :
  core (raw P) -> budget P R -> transport_rank (raw P)<=J -> exists a b (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) B (𝓤 b)) k,
    fst (peel (raw P))=ProductRule A B a b (raw PA) (raw PB) /\
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\
    span k (𝓤 (Nat.max (S a) b)) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    structure_mass (raw PA) + structure_mass (raw PB) <= structure_mass (raw P) /\
    cached (raw PA) /\ cached (raw PB) /\
    transport_rank (raw PA)<=J /\ transport_rank (raw PB)<=J /\ Nat.max (S a) b<=J.
Proof.
  intros HCache HR HJ; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peeled_core _ (raw P) HCache) as HCore.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_rank _ (raw P)) as HJP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_structure _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore,HJP.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,n1, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  split; [reflexivity|].
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [supported] in HB; destruct HB as [HBA HBB]; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height structure_mass transport_rank maximum List.fold_right] in HDP,HMP,HJP; lia.
Qed.

Theorem product_graded_view n G A B T (P : @CertificateFor n G (Π A B) T) R J :
  core (raw P) -> budget P R -> transport_rank (raw P)<=J -> exists a b (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) B (𝓤 b)) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\
    span k (𝓤 (Nat.max (S a) b)) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    structure_mass (raw PA) + structure_mass (raw PB) <= structure_mass (raw P) /\
    cached (raw PA) /\ cached (raw PB) /\
    transport_rank (raw PA)<=J /\ transport_rank (raw PB)<=J /\ Nat.max (S a) b<=J.
Proof.
  intros HC HR HJ; destruct (product_graded_view_exact _ _ _ _ _ P R J HC HR HJ) as [a [b [PA [PB [k [E HQ]]]]]].
  exists a,b,PA,PB,k; exact HQ.
Qed.

Theorem lambda_graded_view_exact n G A t T (P : @CertificateFor n G (lam A t) T) R J :
  core (raw P) -> budget P R -> transport_rank (raw P)<=J -> exists a B (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) t B) k,
    fst (peel (raw P))=AbstractionRule A t B a (raw PA) (raw PB) /\
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\ span k (Π A B) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    structure_mass (raw PA) + structure_mass (raw PB) <= structure_mass (raw P) /\
    cached (raw PA) /\ cached (raw PB) /\
    transport_rank (raw PA)<=J /\ transport_rank (raw PB)<=J /\ a<=J.
Proof.
  intros HCache HR HJ; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peeled_core _ (raw P) HCache) as HCore.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_rank _ (raw P)) as HJP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_structure _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore,HJP.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA Et; subst t0 t1.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB'] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,t2, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB' MB |}, k.
  split; [reflexivity|].
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [supported] in HB; destruct HB as [HBA HBB]; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height structure_mass transport_rank maximum List.fold_right] in HDP,HMP,HJP; lia.
Qed.

Theorem lambda_graded_view n G A t T (P : @CertificateFor n G (lam A t) T) R J :
  core (raw P) -> budget P R -> transport_rank (raw P)<=J -> exists a B (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) t B) k,
    k <= R /\ budget PA (R-k) /\ budget PB (R-k) /\ span k (Π A B) T /\
    height (raw PA) < height (raw P) /\ height (raw PB) < height (raw P) /\
    structure_mass (raw PA) + structure_mass (raw PB) <= structure_mass (raw P) /\
    cached (raw PA) /\ cached (raw PB) /\
    transport_rank (raw PA)<=J /\ transport_rank (raw PB)<=J /\ a<=J.
Proof.
  intros HC HR HJ; destruct (lambda_graded_view_exact _ _ _ _ _ P R J HC HR HJ) as [a [B [PA [PB [k [E HQ]]]]]].
  exists a,B,PA,PB,k; exact HQ.
Qed.

Theorem application_graded_view_exact n G f u T (P : @CertificateFor n G (app f u) T) R J :
  core (raw P) -> budget P R -> transport_rank (raw P)<=J -> exists A B (PF : CertificateFor G f (Π A B))
    (PU : CertificateFor G u A) k,
    fst (peel (raw P))=ApplicationRule f u A B (raw PF) (raw PU) /\
    k <= R /\ budget PF (R-k) /\ budget PU (R-k) /\ span k (B ◁ u) T /\
    height (raw PF) < height (raw P) /\ height (raw PU) < height (raw P) /\
    structure_mass (raw PF) + structure_mass (raw PU) <= structure_mass (raw P) /\
    cached (raw PF) /\ cached (raw PU) /\
    transport_rank (raw PF)<=J /\ transport_rank (raw PU)<=J.
Proof.
  intros HCache HR HJ; destruct (raw_checked P) as [HC [HS HT]].
  pose proof (peeled_core _ (raw P) HCache) as HCore.
  pose proof (peel_correct _ (raw P) G HC) as HP.
  pose proof (peel_rank _ (raw P)) as HJP.
  pose proof (peel_height _ (raw P)) as HDP; pose proof (peel_structure _ (raw P)) as HMP.
  destruct (peel_supported _ (raw P) G R HC HR) as [k [HK [HB HE]]].
  destruct (peel (raw P)) as [q e]; cbn [fst snd] in HP,HB,HE,HDP,HMP,HCore,HJP.
  destruct HP as [HQ [HD [ES _]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as Ef Eu; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HF HU] MF] MU]; apply matchesb_correct in MF,MU.
  exists t1,t2, {| raw := q1; raw_checked := conj HF MF |},
    {| raw := q2; raw_checked := conj HU MU |}, k.
  split; [reflexivity|].
  cbn [core] in HCore; destruct HCore as [HCacheLeft HCacheRight].
  cbn [supported] in HB; destruct HB as [HF' HU']; repeat split; try assumption;
    cbn [raw]; try assumption; cbn [height structure_mass transport_rank maximum List.fold_right] in HDP,HMP,HJP; lia.
Qed.

Theorem application_graded_view n G f u T (P : @CertificateFor n G (app f u) T) R J :
  core (raw P) -> budget P R -> transport_rank (raw P)<=J -> exists A B (PF : CertificateFor G f (Π A B))
    (PU : CertificateFor G u A) k,
    k <= R /\ budget PF (R-k) /\ budget PU (R-k) /\ span k (B ◁ u) T /\
    height (raw PF) < height (raw P) /\ height (raw PU) < height (raw P) /\
    structure_mass (raw PF) + structure_mass (raw PU) <= structure_mass (raw P) /\
    cached (raw PF) /\ cached (raw PU) /\
    transport_rank (raw PF)<=J /\ transport_rank (raw PU)<=J.
Proof.
  intros HC HR HJ; destruct (application_graded_view_exact _ _ _ _ _ P R J HC HR HJ) as [A [B [PF [PU [k [E HQ]]]]]].
  exists A,B,PF,PU,k; exact HQ.
Qed.

Theorem available_graded_classifier n G t T (P : @CertificateFor n G t T) H R J :
  valid_environment G H -> cached (raw P) -> budget P R -> transport_rank (raw P)<=J ->
  exists r (PC : CertificateFor G T (𝓤 r)),
    budget PC R /\ height (raw PC) < height (raw P) /\
    structure_mass (raw PC) < structure_mass (raw P) /\
    transport_rank (raw PC)<=J /\ r<=J /\
    forall K J, execute (raw P) K J = (r,raw PC).
Proof.
  intros HH HP HR HJ.
  pose proof (cached_classifier_rank _ (raw P) G H J HP HJ) as [HJr HJc].
  pose proof (execution_classifier _ (raw P) G H (proj1 (raw_checked P)) HH) as HC.
  rewrite (proj2 (proj2 (raw_checked P))) in HC.
  pose proof (cached_classifier_support _ (raw P) G H R HP HR) as HS.
  pose proof (cached_classifier_height _ (raw P) G H HP) as HD.
  pose proof (cached_classifier_structure _ (raw P) G H HP) as HM.
  destruct (execute (raw P) G H) as [r q] eqn:E; cbn [fst snd] in HC,HS,HD,HM,HJr,HJc.
  exists r, {| raw := q; raw_checked := HC |}; repeat split; try assumption.
  intros K V; rewrite <- (cached_environment_independent _ (raw P) G H K V HP); exact E.
Qed.

End CertificateStructureViews.
Print Assumptions CertificateStructureViews.product_cached_view.
Print Assumptions CertificateStructureViews.lambda_cached_view.
Print Assumptions CertificateStructureViews.application_cached_view.
Print Assumptions CertificateStructureViews.available_classifier.
Print Assumptions CertificateStructureViews.product_graded_view.
Print Assumptions CertificateStructureViews.available_graded_classifier.
