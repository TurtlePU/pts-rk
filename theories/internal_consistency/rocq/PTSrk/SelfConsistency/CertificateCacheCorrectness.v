(** The hereditary cache preserves the literal original checker and producer
    output. Its initialization assumes no normalization or successful run. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateRenaming CertificateSubstitution
  CertificateEqualityOperations CertificatePackets CertificateClassifier
  CertificateClassifierErasure CertificateClassifierBounds CertificateMass CertificateSpanBudget
  CertificateSpanPackets CertificateHereditaryCache PositiveNormalizationSourceCoverage.

Module CertificateCacheCorrectness.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution CertificateRenaming.CertificateRenaming
  CertificateEqualityOperations.CertificateEqualityOperations CertificatePackets.CertificatePackets
  CertificateClassifier.CertificateClassifier CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateMass.CertificateMass
  CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets
  CertificateHereditaryCache.CertificateHereditaryCache
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.

Definition valid_environment {n} (G : Ctx nat n) (H : Fin n -> result n) :=
  forall i, checked G (snd (H i)) (G !! i) (𝓤 (fst (H i))).

Definition packed_environment {n G H} (HH : @valid_environment n G H) : ContextPacket G :=
  fun i => existT _ (fst (H i)) {| raw := snd (H i); raw_checked := HH i |}.

Lemma packed_environment_value n G H (HH : @valid_environment n G H) i :
  environment (packed_environment HH) i = H i.
Proof. unfold environment, output, packed_environment; cbn; destruct (H i); reflexivity. Qed.

Lemma environment_valid n G (HG : @ContextPacket n G) : valid_environment G (environment HG).
Proof. intro i; unfold environment,output; destruct (HG i) as [a P]; exact (raw_checked P). Qed.

Lemma extended_valid n G H A a (p : Certificate n) :
  valid_environment G H -> checked G p A (𝓤 a) ->
  valid_environment (G & A) (extend H a p).
Proof.
  intros HH HP i; dependent elimination i as [fzero | fsucc j].
  - exact (raw_checked (weaken_packet {| raw := p; raw_checked := HP |} A)).
  - exact (raw_checked (weaken_packet {| raw := snd (H j); raw_checked := HH j |} A)).
Qed.

Theorem execution_classifier n (p : Certificate n) G H :
  check G p = true -> valid_environment G H ->
  checked G (snd (execute p G H)) (type p) (𝓤 (fst (execute p G H))).
Proof.
  intros HP HH.
  assert (E : execute p G H = execute p G (environment (packed_environment HH))).
  { apply execute_environment; intro i; symmetry; apply packed_environment_value. }
  rewrite E, <- reconstruct_erases with (HC := HP).
  destruct (reconstruct p G (packed_environment HH) HP) as [a P].
  exact (raw_checked P).
Qed.

Lemma stamp_checked n G (p : Certificate n) c :
  check G p = true -> checked G (snd c) (type p) (𝓤 (fst c)) ->
  check G (stamp p c) = true.
Proof.
  destruct c as [a q]; cbn [fst snd]; intros HP HQ.
  pose (P := {| raw := p; raw_checked := conj HP (conj eq_refl eq_refl) |}).
  pose (Q := {| raw := q; raw_checked := HQ |}).
  exact (proj1 (raw_checked (conversion_certificate P Q (Refl (type p))
    (conj eq_refl (conj eq_refl eq_refl))))).
Qed.

Lemma decorated_matches n (p : Certificate n) G H t A :
  matchesb (decorate p G H) t A = matchesb p t A.
Proof. unfold matchesb; rewrite (proj1 (decorated_fields _ p G H)),
  (proj2 (decorated_fields _ p G H)); reflexivity. Qed.

Theorem decorate_checked n (p : Certificate n) : forall G H,
  check G p = true -> valid_environment G H -> check G (decorate p G H) = true.
Proof.
  induction p; intros G H HP HH.
  all: match goal with |- check _ (decorate ?p _ _) = true =>
    pose proof (execution_classifier _ p G H HP HH) as HC end.
  all: cbn [decorate]; apply stamp_checked; [|exact HC].
  all: cbn [check]; rewrite ?decorated_matches.
  all: cbn [check] in HP; repeat rewrite andb_true_iff in HP |- *.
  all: repeat match goal with HP : _ /\ _ |- _ => destruct HP end.
  all: repeat split; try assumption.
  all: try solve [eapply IHp1; eassumption].
  all: try solve [eapply IHp2; eassumption].
  all: eapply IHp2; [eassumption |].
  all: apply extended_valid; [exact HH | split; [eassumption | apply matchesb_correct; eassumption]].
Qed.

Theorem decorated_checked n G (p : Certificate n) t A H :
  checked G p t A -> valid_environment G H -> checked G (decorate p G H) t A.
Proof.
  intros [HP [HS HT]] HH; split; [apply decorate_checked; assumption |].
  unfold matches.
  rewrite (proj1 (decorated_fields _ p G H)),(proj2 (decorated_fields _ p G H)); auto.
Qed.

Theorem producer_output n (p : Certificate n) : forall G H,
  produce G (decorate p G H) = produce G p.
Proof.
  induction p; intros G H; cbn [decorate stamp produce subject type];
    rewrite ?IHp1,?IHp2; reflexivity.
Qed.

Theorem available_classifier n G t T (P : @CertificateFor n G t T) H R :
  valid_environment G H -> cached (raw P) -> budget P R ->
  exists r (PC : CertificateFor G T (𝓤 r)),
    budget PC R /\ height (raw PC) < height (raw P) /\
    certificate_mass (raw PC) < certificate_mass (raw P) /\
    forall K J, execute (raw P) K J = (r,raw PC).
Proof.
  intros HH HP HR.
  pose proof (execution_classifier _ (raw P) G H (proj1 (raw_checked P)) HH) as HC.
  rewrite (proj2 (proj2 (raw_checked P))) in HC.
  pose proof (cached_classifier_support _ (raw P) G H R HP HR) as HS.
  pose proof (cached_classifier_height _ (raw P) G H HP) as HD.
  pose proof (cached_classifier_mass _ (raw P) G H HP) as HM.
  destruct (execute (raw P) G H) as [r q] eqn:E; cbn [fst snd] in HC,HS,HD,HM.
  exists r, {| raw := q; raw_checked := HC |}; repeat split; try assumption.
  intros K J; rewrite <- (cached_environment_independent _ (raw P) G H K J HP); exact E.
Qed.

End CertificateCacheCorrectness.
Print Assumptions CertificateCacheCorrectness.execution_classifier.
Print Assumptions CertificateCacheCorrectness.decorate_checked.
Print Assumptions CertificateCacheCorrectness.decorated_checked.
Print Assumptions CertificateCacheCorrectness.producer_output.
Print Assumptions CertificateCacheCorrectness.available_classifier.
