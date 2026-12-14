(** Retained classifier payloads survive ACTUAL skeleton transport. This raw
    structural invariant uses no typing, normalization or rank coherence. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming CertificateSubstitution
  CertificateHereditaryCache CertificatePayloadCache CertificateTypingSkeleton CertificateSkeletonSubstitution
  CertificateSkeletonPackets CertificateSkeletonViews CertificateSkeletonTransport CertificateSkeletonPaths
  CertificateParallelTraces.

Module CertificateSkeletonReady.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming CertificateSubstitution.CertificateSubstitution
  CertificateHereditaryCache.CertificateHereditaryCache CertificatePayloadCache.CertificatePayloadCache
  CertificateTypingSkeleton.CertificateTypingSkeleton CertificateSkeletonPackets.CertificateSkeletonPackets
  CertificateSkeletonViews.CertificateSkeletonViews CertificateSkeletonTransport.CertificateSkeletonTransport
  CertificateParallelTraces.CertificateParallelTraces.

Lemma strip_cache n (p : Certificate n) : (core (strip p)<->core p) /\ (cached (strip p)<->cached p).
Proof. induction p; cbn [strip core cached]; tauto. Qed.
Lemma strip_payloads n (p : Certificate n) : payloads (strip p)<->payloads p.
Proof.
  induction p; cbn [strip payloads]; try tauto.
  rewrite (proj2 (strip_cache _ p2)); tauto.
Qed.
Lemma strip_ready n (p : Certificate n) : ready (strip p)<->ready p.
Proof. unfold ready; rewrite (proj2 (strip_cache _ p)),strip_payloads; reflexivity. Qed.

Lemma replace_shape n (p : Certificate n) : forall m s qs,
  strip (@CertificateSkeletonSubstitution.replace n p m s qs)=strip (replace_certificate p s qs).
Proof.
  induction p; intros; cbn [CertificateSkeletonSubstitution.replace replace_certificate strip];
    rewrite ?IHp1,?IHp2; reflexivity.
Qed.
Lemma replace_ready n (p : Certificate n) m s qs :
  ready p -> (forall i,core (qs i)) -> (forall i,payloads (qs i)) ->
  ready (@CertificateSkeletonSubstitution.replace n p m s qs).
Proof.
  intros HP HC HQ; apply (proj1 (strip_ready _ _)); rewrite replace_shape.
  apply (proj2 (strip_ready _ _)),ready_replaced; assumption.
Qed.
Lemma substitute_ready n (G : Ctx nat n) u p q :
  ready p -> core q -> payloads q -> ready (substitute G u p q).
Proof.
  intros HP HC HQ; unfold substitute; apply replace_ready; [exact HP| |];
    intro i; dependent elimination i; cbn [fin_match core payloads]; assumption || exact I.
Qed.
Lemma binder_ready n (G : Ctx nat n) A A' a pA p :
  cached pA -> ready p -> ready (binder G A A' a pA p).
Proof.
  intros HA HP; unfold binder; apply replace_ready; [exact HP| |].
  - intro i; dependent elimination i; exact I.
  - intro i; dependent elimination i; cbn [fin_match convert payloads]; [|exact I].
    split; [exact I|apply (proj2 (renamed_cache _ _ _ _)),HA].
Qed.
Lemma convert_ready n t A B a (p q : Certificate n) :
  core p -> payloads p -> cached q -> ready (convert t A B a p q).
Proof. intros HP HQ HC; exact (conj HP (conj HQ HC)). Qed.

Lemma head_payloads n (p : Certificate n) : payloads p -> payloads (head p).
Proof. induction p; cbn [payloads head]; tauto. Qed.
Lemma stored_cached n (p : Certificate n) a q :
  ready p -> stored p=Some (a,q) -> cached q.
Proof.
  intros [HC HP] E; destruct p; cbn [stored] in E; try discriminate.
  injection E as <- <-; exact (proj2 HP).
Qed.
Lemma product_ready n (p : Certificate n) a b pa pb :
  ready p -> product_fields p=Some (a,(b,(pa,pb))) -> ready pa /\ ready pb.
Proof.
  intros [HC HP] E; pose proof (head_core _ _ (cached_core _ _ HC)) as HH.
  pose proof (head_payloads _ _ HP) as HL; unfold product_fields in E.
  destruct (head p); try discriminate; injection E as <- <- <- <-.
  cbn [core payloads] in HH,HL; unfold ready; tauto.
Qed.
Lemma lambda_ready n (p : Certificate n) a C pa pb :
  ready p -> lambda_fields p=Some (a,(C,(pa,pb))) -> ready pa /\ ready pb.
Proof.
  intros [HC HP] E; pose proof (head_core _ _ (cached_core _ _ HC)) as HH.
  pose proof (head_payloads _ _ HP) as HL; unfold lambda_fields in E.
  destruct (head p); try discriminate; injection E as <- <- <- <-.
  cbn [core payloads] in HH,HL; unfold ready; tauto.
Qed.
Lemma application_ready n (p : Certificate n) A B pf pu :
  ready p -> application_fields p=Some (A,(B,(pf,pu))) -> ready pf /\ ready pu.
Proof.
  intros [HC HP] E; pose proof (head_core _ _ (cached_core _ _ HC)) as HH.
  pose proof (head_payloads _ _ HP) as HL; unfold application_fields in E.
  destruct (head p); try discriminate; injection E as <- <- <- <-.
  cbn [core payloads] in HH,HL; unfold ready; tauto.
Qed.

Theorem visit_ready n (s : instruction n) : forall G p q,
  ready p -> visit s G p=Some q -> ready q.
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G p q HP; cbn [visit].
  - intro E; injection E as <-; apply strip_ready,HP.
  - destruct (stored p) as [[r pc]|] eqn:EC,(product_fields p) as [[i [j [pa pb]]]|] eqn:EP; try discriminate.
    pose proof (stored_cached _ _ _ _ HP EC) as CC; destruct (product_ready _ _ _ _ _ _ HP EP) as [CA CB].
    destruct (visit a G pa) as [qa|] eqn:EA,(visit b (G & source a) pb) as [qb|] eqn:EB; try discriminate.
    intro E; injection E as <-; specialize (IHa _ _ _ CA EA); specialize (IHb _ _ _ CB EB).
    pose proof (binder_ready _ G (source a) (target a) i (strip pa) qb
      (proj2 (proj2 (strip_cache _ pa)) (proj1 CA)) IHb) as HB.
    apply convert_ready; [exact (conj (proj1 IHa) (proj1 HB))|exact (conj (proj2 IHa) (proj2 HB))|].
    apply (proj2 (strip_cache _ pc)),CC.
  - destruct (stored p) as [[r pc]|] eqn:EC,(lambda_fields p) as [[i [C [pa pb]]]|] eqn:EP; try discriminate.
    pose proof (stored_cached _ _ _ _ HP EC) as CC; destruct (lambda_ready _ _ _ _ _ _ HP EP) as [CA CB].
    destruct (visit a G pa) as [qa|] eqn:EA,(visit b (G & source a) pb) as [qb|] eqn:EB; try discriminate.
    intro E; injection E as <-; specialize (IHa _ _ _ CA EA); specialize (IHb _ _ _ CB EB).
    pose proof (binder_ready _ G (source a) (target a) i (strip pa) qb
      (proj2 (proj2 (strip_cache _ pa)) (proj1 CA)) IHb) as HB.
    apply convert_ready; [exact (conj (proj1 IHa) (proj1 HB))|exact (conj (proj2 IHa) (proj2 HB))|].
    apply (proj2 (strip_cache _ pc)),CC.
  - destruct (stored p) as [[r pc]|] eqn:EC,(application_fields p) as [[A [B [pf pu]]]|] eqn:EP; try discriminate.
    pose proof (stored_cached _ _ _ _ HP EC) as CC; destruct (application_ready _ _ _ _ _ _ HP EP) as [CF CU].
    destruct (visit f G pf) as [qf|] eqn:EF,(visit u G pu) as [qu|] eqn:EU; try discriminate.
    intro E; injection E as <-; specialize (IHf _ _ _ CF EF); specialize (IHu _ _ _ CU EU).
    apply convert_ready; [exact (conj (proj1 IHf) (proj1 IHu))|exact (conj (proj2 IHf) (proj2 IHu))|].
    apply (proj2 (strip_cache _ pc)),CC.
  - destruct (stored p) as [[r pc]|] eqn:EC,(application_fields p) as [[A [B [pf pu]]]|] eqn:EP; try discriminate.
    pose proof (stored_cached _ _ _ _ HP EC) as CC; destruct (application_ready _ _ _ _ _ _ HP EP) as [CF CU].
    destruct (lambda_fields pf) as [[i [C [pa pb]]]|] eqn:EL; try discriminate.
    destruct (lambda_ready _ _ _ _ _ _ CF EL) as [CA CB].
    destruct (visit b (G & Ann) pb) as [qb|] eqn:EB,(visit u G pu) as [qu|] eqn:EU; try discriminate.
    intro E; injection E as <-; specialize (IHb _ _ _ CB EB); specialize (IHu _ _ _ CU EU).
    assert (QU : ready (convert (target u) A Ann i qu (strip pa))).
    { apply convert_ready; [apply cached_core;exact (proj1 IHu)|exact (proj2 IHu)|].
      apply (proj2 (strip_cache _ pa));exact (proj1 CA). }
    pose proof (substitute_ready _ G (target u) qb _ IHb (cached_core _ _ (proj1 QU)) (proj2 QU)) as HQ.
    apply convert_ready; [apply cached_core;exact (proj1 HQ)|exact (proj2 HQ)|].
    apply (proj2 (strip_cache _ pc)),CC.
Qed.

Theorem follow_ready n (ss : list (instruction n)) : forall G p q,
  ready p -> CertificateSkeletonPaths.follow ss G p=Some q -> ready q.
Proof.
  induction ss as [|s ss IH]; intros G p q HP; cbn [CertificateSkeletonPaths.follow].
  - intro E; injection E as <-; apply strip_ready,HP.
  - destruct (visit s G p) as [r|] eqn:E; [|discriminate].
    apply IH;exact (visit_ready _ _ _ _ _ HP E).
Qed.

End CertificateSkeletonReady.
Print Assumptions CertificateSkeletonReady.visit_ready.
Print Assumptions CertificateSkeletonReady.follow_ready.
