(** One finite additional cache layer. The main derivation is cached as
    before, and its stored classifier premises are themselves main-cached.
    No recursive caching of classifiers of classifiers is required here. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRenaming CertificateSubstitution CertificateEqualityOperations CertificatePackets CertificateClassifierErasure
  CertificateClassifierBounds CertificateMass CertificateSpanPackets
  CertificateHereditaryCache CertificateCacheCorrectness PositiveNormalizationSourceCoverage.

Module CertificatePayloadCache.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificatePackets.CertificatePackets
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateClassifierErasure.CertificateClassifierErasure CertificateClassifierBounds.CertificateClassifierBounds
  CertificateMass.CertificateMass CertificateSpanPackets.CertificateSpanPackets
  CertificateHereditaryCache.CertificateHereditaryCache CertificateCacheCorrectness.CertificateCacheCorrectness
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.

Fixpoint payloads {n} (p : Certificate n) : Prop :=
  match p with
  | SortRule _ | VariableRule _ _ => True
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q => payloads p /\ payloads q
  | ConversionRule _ _ _ _ p q _ => payloads p /\ cached q
  end.
Definition ready {n} (p : Certificate n) := cached p /\ payloads p.

Fixpoint decorate_payloads {n} (p : Certificate n) (G : Ctx nat n)
  (H : Fin n -> result n) : Certificate n :=
  match p in Certificate k return Ctx nat k -> (Fin k -> result k) -> Certificate k with
  | SortRule a => fun _ _ => SortRule a
  | VariableRule i A => fun _ _ => VariableRule i A
  | ProductRule A B a b p q => fun G H => ProductRule A B a b
      (decorate_payloads p G H) (decorate_payloads q (G & A) (extend H a p))
  | AbstractionRule A t B a p q => fun G H => AbstractionRule A t B a
      (decorate_payloads p G H) (decorate_payloads q (G & A) (extend H a p))
  | ApplicationRule f u A B p q => fun G H => ApplicationRule f u A B
      (decorate_payloads p G H) (decorate_payloads q G H)
  | ConversionRule t A B a p q e => fun G H => ConversionRule t A B a
      (decorate_payloads p G H) (decorate q G H) e
  end G H.

Definition initialize {n} (p : Certificate n) G H :=
  decorate_payloads (decorate p G H) G H.

Lemma payload_fields n (p : Certificate n) G H :
  subject (decorate_payloads p G H) = subject p /\
  type (decorate_payloads p G H) = type p.
Proof. destruct p; split; reflexivity. Qed.

Lemma payload_matches n (p : Certificate n) G H t A :
  matchesb (decorate_payloads p G H) t A = matchesb p t A.
Proof. unfold matchesb; rewrite (proj1 (payload_fields _ p G H)),
  (proj2 (payload_fields _ p G H)); reflexivity. Qed.

Theorem payloads_decorated n (p : Certificate n) : forall G H,
  payloads (decorate_payloads p G H).
Proof.
  induction p; intros G H; cbn [decorate_payloads payloads]; try exact I;
    split; auto using decorated.
Qed.

Lemma cache_preserved n (p : Certificate n) : forall G H,
  (core p -> core (decorate_payloads p G H)) /\
  (cached p -> cached (decorate_payloads p G H)).
Proof.
  induction p; intros G H; cbn [decorate_payloads core cached]; try tauto;
    split; intro HP; try contradiction.
  all: try (destruct HP as [HP HQ]; split;
    [apply (proj2 (IHp1 _ _)),HP | apply (proj2 (IHp2 _ _)),HQ]).
  all: apply (proj1 (IHp1 _ _)),HP.
Qed.

Theorem initialized_ready n (p : Certificate n) G H : ready (initialize p G H).
Proof.
  split; [apply (proj2 (cache_preserved _ _ _ _)),decorated | apply payloads_decorated].
Qed.

Theorem payload_check n (p : Certificate n) : forall G H,
  check G p = true -> valid_environment G H -> check G (decorate_payloads p G H) = true.
Proof.
  induction p; intros G H HP HH; cbn [decorate_payloads check];
    rewrite ?payload_matches, ?decorated_matches.
  all: cbn [check] in HP; repeat rewrite andb_true_iff in HP |- *.
  all: repeat match goal with HP : _ /\ _ |- _ => destruct HP end.
  all: repeat split; try assumption.
  all: try solve [eapply IHp1; eassumption].
  all: try solve [eapply IHp2; eassumption].
  all: try solve [eapply decorate_checked; eassumption].
  all: eapply IHp2; [eassumption |].
  all: apply extended_valid; [exact HH | split; [eassumption | apply matchesb_correct; eassumption]].
Qed.

Theorem initialized_checked n G (p : Certificate n) t A H :
  checked G p t A -> valid_environment G H -> checked G (initialize p G H) t A.
Proof.
  intros HP HH; pose proof (decorated_checked _ _ _ _ _ _ HP HH) as HD.
  destruct HD as [HC [HS HT]]; split; [apply payload_check; assumption |].
  unfold matches,initialize; rewrite (proj1 (payload_fields _ _ _ _)),
    (proj2 (payload_fields _ _ _ _)); auto.
Qed.

Theorem payload_producer_output n (p : Certificate n) : forall G H,
  produce G (decorate_payloads p G H) = produce G p.
Proof.
  induction p; intros G H; cbn [decorate_payloads produce];
    rewrite ?IHp1,?IHp2; reflexivity.
Qed.
Corollary initialized_producer_output n (p : Certificate n) G H :
  produce G (initialize p G H) = produce G p.
Proof. unfold initialize; rewrite payload_producer_output,producer_output; reflexivity. Qed.

Lemma renamed_payloads n (p : Certificate n) : forall m rho,
  payloads p -> payloads (@rename_certificate n p m rho).
Proof.
  induction p; intros m rho HP; cbn [rename_certificate payloads] in *; try exact I.
  all: destruct HP as [HP HQ]; split; [apply IHp1,HP |].
  all: try (apply IHp2,HQ).
  apply (proj2 (renamed_cache _ _ _ _)),HQ.
Qed.

Lemma lifted_payloads n m s (qs : Fin n -> Certificate m) A :
  (forall i, payloads (qs i)) -> forall i, payloads (lift_certificates s qs A i).
Proof.
  intros HQ i; dependent elimination i as [fzero | fsucc j];
    cbn [lift_certificates fin_match payloads]; [exact I | apply renamed_payloads,HQ].
Qed.

Theorem replaced_payloads n (p : Certificate n) : forall m s qs,
  payloads p -> (forall i, core (qs i)) -> (forall i, payloads (qs i)) ->
  payloads (@replace_certificate n p m s qs).
Proof.
  induction p; intros m s qs HP HC HQ; cbn [payloads replace_certificate] in *;
    try exact I; try apply HQ.
  all: destruct HP as [HP HOther]; split; [apply IHp1; assumption |].
  - apply IHp2; [exact HOther | apply lifted_core,HC | apply lifted_payloads,HQ].
  - apply IHp2; [exact HOther | apply lifted_core,HC | apply lifted_payloads,HQ].
  - apply IHp2; assumption.
  - apply replacement_cached; assumption.
Qed.

Corollary ready_replaced n (p : Certificate n) m s qs :
  ready p -> (forall i, core (qs i)) -> (forall i, payloads (qs i)) ->
  ready (@replace_certificate n p m s qs).
Proof.
  intros [HP HQ] HC HS; split;
    [apply replacement_cached | apply replaced_payloads]; assumption.
Qed.

Lemma substitution_payloads n G A t T u
  (P : @CertificateFor (S n) (G & A) t T) (Q : CertificateFor G u A) :
  payloads (raw P) -> core (raw Q) -> payloads (raw Q) ->
  payloads (raw (substitution_certificate P Q)).
Proof.
  intros HP HQ HC; cbn [substitution_certificate raw]; apply replaced_payloads.
  - exact HP.
  - intro i; dependent elimination i as [fzero | fsucc j];
      cbn [fin_match variable_certificate raw core]; assumption || exact I.
  - intro i; dependent elimination i as [fzero | fsucc j];
      cbn [fin_match variable_certificate raw payloads]; assumption || exact I.
Qed.

Lemma substitution_ready n G A t T u
  (P : @CertificateFor (S n) (G & A) t T) (Q : CertificateFor G u A) :
  ready (raw P) -> core (raw Q) -> payloads (raw Q) ->
  ready (raw (substitution_certificate P Q)).
Proof.
  intros [HP HCP] HQ HCQ; split;
    [apply substituted_cached | apply substitution_payloads]; assumption.
Qed.

Lemma binder_payloads n G A A' a t T
  (PA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A') (P : CertificateFor (G & A) t T) :
  cached (raw PA) -> payloads (raw P) ->
  payloads (raw (binder_certificate PA e HE P)).
Proof.
  intros HA HP; cbn [binder_certificate raw]; apply replaced_payloads.
  - exact HP.
  - intro i; dependent elimination i as [fzero | fsucc j]; exact I.
  - intro i; dependent elimination i as [fzero | fsucc j]; [|exact I].
    split; [exact I | apply (proj2 (renamed_cache _ _ _ _)),HA].
Qed.

Lemma binder_ready n G A A' a t T
  (PA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A') (P : CertificateFor (G & A) t T) :
  cached (raw PA) -> ready (raw P) -> ready (raw (binder_certificate PA e HE P)).
Proof.
  intros HA [HP HCP]; split; [|apply binder_payloads; assumption].
  cbn [binder_certificate raw]; apply replacement_cached; [exact HP |].
  intro i; dependent elimination i as [fzero | fsucc j]; exact I.
Qed.

Lemma cached_payload n (p : Certificate n) G H : ready p -> cached (snd (execute p G H)).
Proof. destruct p; intros [HP HQ]; try contradiction; exact (proj2 HQ). Qed.

Theorem available_cached_classifier n G t T (P : @CertificateFor n G t T) H R :
  valid_environment G H -> ready (raw P) -> budget P R ->
  exists r (PC : CertificateFor G T (𝓤 r)),
    cached (raw PC) /\ budget PC R /\ height (raw PC) < height (raw P) /\
    certificate_mass (raw PC) < certificate_mass (raw P) /\
    forall K J, execute (raw P) K J = (r,raw PC).
Proof.
  intros HH HP HR; pose proof (cached_payload _ (raw P) G H HP) as HC.
  destruct (available_classifier _ _ _ _ P H R HH (proj1 HP) HR)
    as [r [PC [HS [HD [HM HE]]]]].
  rewrite (HE G H) in HC; exists r,PC; repeat split; assumption.
Qed.

End CertificatePayloadCache.
Print Assumptions CertificatePayloadCache.substitution_ready.
Print Assumptions CertificatePayloadCache.binder_ready.
Print Assumptions CertificatePayloadCache.initialized_ready.
Print Assumptions CertificatePayloadCache.initialized_checked.
Print Assumptions CertificatePayloadCache.initialized_producer_output.
Print Assumptions CertificatePayloadCache.ready_replaced.
Print Assumptions CertificatePayloadCache.available_cached_classifier.
