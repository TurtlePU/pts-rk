(** Proof-only classifier caches made entirely of original conversion rules.
    The main derivation is annotated recursively; classifier payloads are
    retained as ordinary original certificates. No new typing rule is added. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations CertificatePackets
  CertificateClassifierErasure CertificateClassifierBounds CertificateMass
  CertificateSpanBudget CertificateParallelSpans.

Module CertificateHereditaryCache.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateMass.CertificateMass
  CertificateSpanBudget.CertificateSpanBudget CertificateParallelSpans.CertificateParallelSpans.

Fixpoint cached {n} (p : Certificate n) : Prop :=
  match p with
  | ConversionRule _ _ _ _ p _ _ => core p
  | _ => False
  end
with core {n} (p : Certificate n) : Prop :=
  match p with
  | SortRule _ | VariableRule _ _ => True
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q => cached p /\ cached q
  | ConversionRule _ _ _ _ p _ _ => core p
  end.

Lemma cached_core n (p : Certificate n) : cached p -> core p.
Proof. destruct p; cbn [cached core]; tauto. Qed.

Definition stamp {n} (p : Certificate n) (c : result n) :=
  ConversionRule (subject p) (type p) (type p) (fst c) p (snd c) (Refl (type p)).

Lemma stamp_cached n (p : Certificate n) c : core p -> cached (stamp p c).
Proof. exact (fun H => H). Qed.
Lemma stamp_subject n (p : Certificate n) c : subject (stamp p c) = subject p.
Proof. reflexivity. Qed.
Lemma stamp_type n (p : Certificate n) c : type (stamp p c) = type p.
Proof. reflexivity. Qed.
Lemma stamp_classifies n (p : Certificate n) c G H : execute (stamp p c) G H = c.
Proof. destruct c; reflexivity. Qed.

Fixpoint decorate {n} (p : Certificate n) (G : Ctx nat n)
  (H : Fin n -> result n) : Certificate n :=
  match p in Certificate k return Ctx nat k -> (Fin k -> result k) -> Certificate k with
  | SortRule i => fun G H => stamp (SortRule i) (execute (SortRule i) G H)
  | VariableRule i A => fun G H => stamp (VariableRule i A) (H i)
  | ProductRule A B a b p q => fun G H =>
      stamp (ProductRule A B a b (decorate p G H)
        (decorate q (G & A) (extend H a p)))
        (execute (ProductRule A B a b p q) G H)
  | AbstractionRule A t B a p q => fun G H =>
      stamp (AbstractionRule A t B a (decorate p G H)
        (decorate q (G & A) (extend H a p)))
        (execute (AbstractionRule A t B a p q) G H)
  | ApplicationRule t u A B p q => fun G H =>
      stamp (ApplicationRule t u A B (decorate p G H) (decorate q G H))
        (execute (ApplicationRule t u A B p q) G H)
  | ConversionRule t A B a p q e => fun G H =>
      stamp (ConversionRule t A B a (decorate p G H) q e) (a,q)
  end G H.

Theorem decorated n (p : Certificate n) : forall G H, cached (decorate p G H).
Proof.
  induction p; intros G H; cbn [decorate]; apply stamp_cached;
    cbn [core]; try exact I; try (split; auto).
  apply cached_core, IHp1.
Qed.

Theorem decorated_fields n (p : Certificate n) G H :
  subject (decorate p G H) = subject p /\ type (decorate p G H) = type p.
Proof. destruct p; split; reflexivity. Qed.

Theorem decorated_classifier n (p : Certificate n) G H K J :
  execute (decorate p G H) K J = execute p G H.
Proof. destruct p; cbn [decorate]; apply stamp_classifies. Qed.

Lemma renamed_cache n (p : Certificate n) : forall m f,
  (core p -> core (@rename_certificate n p m f)) /\
  (cached p -> cached (@rename_certificate n p m f)).
Proof.
  induction p; intros m rho; cbn [core cached rename_certificate];
    try tauto; split; intros HP; try contradiction.
  all: try (destruct HP as [HP HQ]; split;
    [apply (proj2 (IHp1 _ _)),HP | apply (proj2 (IHp2 _ _)),HQ]).
  all: apply (proj1 (IHp1 _ _)),HP.
Qed.

Lemma lifted_core n m s (qs : Fin n -> Certificate m) A :
  (forall i, core (qs i)) -> forall i, core (lift_certificates s qs A i).
Proof.
  intros HQ i; dependent elimination i as [fzero | fsucc j];
    cbn [lift_certificates fin_match core]; [exact I |].
  apply (proj1 (renamed_cache _ (qs j) _ _)),HQ.
Qed.

Theorem replaced_cache n (p : Certificate n) : forall m s qs,
  (forall i, core (qs i)) ->
  (core p -> core (@replace_certificate n p m s qs)) /\
  (cached p -> cached (@replace_certificate n p m s qs)).
Proof.
  induction p; intros m s qs HQ; cbn [core cached replace_certificate];
    try tauto; split; intros HP; try contradiction.
  - apply HQ.
  - destruct HP as [HP HR]; split.
    + apply (proj2 (IHp1 _ _ _ HQ)),HP.
    + apply (proj2 (IHp2 _ _ _ (lifted_core _ _ _ _ _ HQ))),HR.
  - destruct HP as [HP HR]; split.
    + apply (proj2 (IHp1 _ _ _ HQ)),HP.
    + apply (proj2 (IHp2 _ _ _ (lifted_core _ _ _ _ _ HQ))),HR.
  - destruct HP as [HP HR]; split;
      [apply (proj2 (IHp1 _ _ _ HQ)),HP | apply (proj2 (IHp2 _ _ _ HQ)),HR].
  - apply (proj1 (IHp1 _ _ _ HQ)),HP.
  - apply (proj1 (IHp1 _ _ _ HQ)),HP.
Qed.

Theorem cached_classifier_support n (p : Certificate n) G H R :
  cached p -> supported p R -> supported (snd (execute p G H)) R.
Proof.
  destruct p; cbn [cached]; try contradiction.
  intros _ [k [HK [HP [HQ HE]]]]; exact HQ.
Qed.
Theorem cached_classifier_height n (p : Certificate n) G H :
  cached p -> height (snd (execute p G H)) < height p.
Proof. destruct p; cbn [cached execute snd height]; try tauto; lia. Qed.
Theorem cached_classifier_mass n (p : Certificate n) G H :
  cached p -> certificate_mass (snd (execute p G H)) < certificate_mass p.
Proof. destruct p; cbn [cached execute snd certificate_mass]; try tauto; lia. Qed.

Lemma cached_environment_independent n (p : Certificate n) G H K J :
  cached p -> execute p G H = execute p K J.
Proof. destruct p; cbn [cached]; try contradiction; reflexivity. Qed.

Corollary replacement_cached n (p : Certificate n) m s qs :
  cached p -> (forall i, core (qs i)) ->
  cached (@replace_certificate n p m s qs).
Proof. intros HP HQ; exact (proj2 (replaced_cache _ p _ _ _ HQ) HP). Qed.

Corollary substituted_cached n G A t T u (P : @CertificateFor (S n) (G & A) t T)
  (Q : CertificateFor G u A) :
  cached (raw P) -> core (raw Q) -> cached (raw (substitution_certificate P Q)).
Proof.
  intros HP HQ; cbn [substitution_certificate raw].
  apply replacement_cached; [exact HP |].
  intro i; dependent elimination i as [fzero | fsucc j];
    cbn [fin_match variable_certificate raw core]; assumption || exact I.
Qed.

End CertificateHereditaryCache.
Print Assumptions CertificateHereditaryCache.decorated.
Print Assumptions CertificateHereditaryCache.decorated_fields.
Print Assumptions CertificateHereditaryCache.decorated_classifier.
Print Assumptions CertificateHereditaryCache.replaced_cache.
Print Assumptions CertificateHereditaryCache.cached_classifier_support.
Print Assumptions CertificateHereditaryCache.cached_classifier_height.
Print Assumptions CertificateHereditaryCache.cached_classifier_mass.
Print Assumptions CertificateHereditaryCache.substituted_cached.
