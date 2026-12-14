(** A stable transport allowance for ORIGINAL certificate fields. It also
    counts the computed product sort max(S a,b), which literal rank alone
    omits. This allowance is at most one above literal certificate rank. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations CertificatePackets
  CertificateRankBounds CertificateBetaTransport.
Import ListNotations.

Module CertificateStructureRanks.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateRankBounds.CertificateRankBounds
  CertificateBetaTransport.CertificateBetaTransport.

Fixpoint transport_rank {n} (p : Certificate n) : nat :=
  match p with
  | SortRule a => a
  | VariableRule i A => maxRankLiteral A
  | ProductRule A B a b p q => maximum [maxRankLiteral A;maxRankLiteral B;S a;b;transport_rank p;transport_rank q]
  | AbstractionRule A t B a p q => maximum [maxRankLiteral A;maxRankLiteral t;maxRankLiteral B;a;transport_rank p;transport_rank q]
  | ApplicationRule t u A B p q => maximum [maxRankLiteral t;maxRankLiteral u;maxRankLiteral A;maxRankLiteral B;transport_rank p;transport_rank q]
  | ConversionRule t A B a p q e => maximum [maxRankLiteral t;maxRankLiteral A;maxRankLiteral B;a;transport_rank p;transport_rank q;equality_rank e]
  end.

Lemma literal_bound n (p : Certificate n) : certificate_rank p<=transport_rank p.
Proof. induction p; cbn [certificate_rank transport_rank maximum fold_right]; lia. Qed.
Lemma allowance_bound n (p : Certificate n) : transport_rank p<=S (certificate_rank p).
Proof. induction p; cbn [certificate_rank transport_rank maximum fold_right]; lia. Qed.
Lemma subject_rank n (p : Certificate n) : maxRankLiteral (subject p)<=transport_rank p.
Proof. destruct p; cbn [subject transport_rank maximum fold_right maxRankLiteral]; lia. Qed.
Lemma type_rank n (p : Certificate n) : maxRankLiteral (type p)<=transport_rank p.
Proof.
  destruct p; cbn [type transport_rank maximum fold_right maxRankLiteral]; try lia.
  pose proof (literal_subst t2 t0); lia.
Qed.
Lemma packet_subject_rank n G t A (p : @CertificateFor n G t A) :
  maxRankLiteral t<=transport_rank (raw p).
Proof. pose proof (subject_rank _ (raw p)) as H; rewrite (proj1 (proj2 (raw_checked p))) in H; exact H. Qed.
Lemma packet_type_rank n G t A (p : @CertificateFor n G t A) :
  maxRankLiteral A<=transport_rank (raw p).
Proof. pose proof (type_rank _ (raw p)) as H; rewrite (proj2 (proj2 (raw_checked p))) in H; exact H. Qed.

Lemma transport_rename n (p : Certificate n) : forall m f,
  transport_rank (@rename_certificate n p m f) = transport_rank p.
Proof.
  induction p; intros; cbn [rename_certificate transport_rank maximum fold_right];
    rewrite ?literal_rename, ?equality_rename_rank, ?IHp1, ?IHp2; reflexivity.
Qed.

Lemma lift_transport_ranks n m (s : Fin n -> Term nat m) qs A R :
  (forall i, maxRankLiteral (s i) <= R) ->
  (forall i, transport_rank (qs i) <= R) -> maxRankLiteral A <= R ->
  forall i, transport_rank (lift_certificates s qs A i) <= R.
Proof.
  intros HS HQ HA i; dependent elimination i as [fzero|fsucc j].
  - change (maxRankLiteral (shift (replace s A)) <= R).
    unfold shift; rewrite literal_rename; apply literal_replace; assumption.
  - change (transport_rank (rename_certificate (qs j) fsucc) <= R).
    rewrite transport_rename; apply HQ.
Qed.
Theorem transport_replace n (p : Certificate n) : forall m s qs R,
  transport_rank p <= R -> (forall i, maxRankLiteral (s i) <= R) ->
  (forall i, transport_rank (qs i) <= R) ->
  transport_rank (@replace_certificate n p m s qs) <= R.
Proof.
  induction p; intros m s qs R HP HS HQ;
    cbn [replace_certificate transport_rank maximum fold_right] in *;
    repeat apply Nat.max_lub; try lia;
    eauto using literal_replace, transpose_rank, lift_transport_ranks, equality_replace_rank.
  all: first [eapply literal_replace|eapply equality_replace_rank|eapply IHp1|eapply IHp2];
    try lia; auto using transpose_rank.
  all: apply lift_transport_ranks; try assumption; lia.
Qed.

Lemma substitution_packet_rank n G A t T u
  (p : @CertificateFor (S n) (G & A) t T) (q : CertificateFor G u A) R :
  context_rank G <= R -> transport_rank (raw p) <= R -> transport_rank (raw q) <= R ->
  transport_rank (raw (substitution_certificate p q)) <= R.
Proof.
  intros HG HP HQ; pose proof (packet_subject_rank _ _ _ _ q) as HU.
  cbn [substitution_certificate raw]; apply transport_replace; [exact HP| |].
  - intro i; dependent elimination i as [fzero|fsucc j];cbn [fin_match maxRankLiteral];lia.
  - intro i; dependent elimination i as [fzero|fsucc j];cbn [fin_match]; [exact HQ|].
    change (maxRankLiteral (G !! j) <= R); pose proof (lookup_rank _ G j);lia.
Qed.

Lemma binder_packet_rank n G A A' a t T
  (pA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (p : CertificateFor (G & A) t T) R :
  context_rank G <= R -> a <= R -> transport_rank (raw pA) <= R ->
  equality_rank e <= R -> transport_rank (raw p) <= R ->
  transport_rank (raw (binder_certificate pA e HE p)) <= R.
Proof.
  intros HG Ha HA He HP.
  pose proof (packet_subject_rank _ _ _ _ pA) as HRA.
  pose proof (equality_endpoint_ranks _ e) as [_ HRA']; rewrite (proj2 (proj2 HE)) in HRA'.
  cbn [binder_certificate raw]; apply transport_replace; [exact HP|intro i;cbn;lia|].
  intro i; dependent elimination i as [fzero|fsucc j].
  - cbn [fin_match conversion_certificate variable_certificate weaken_packet raw transport_rank maximum fold_right].
    rewrite transport_rename,equality_rename_rank.
    cbn [equality_rank maxRankLiteral index ctx_top ctx_pred fin_match];
      unfold shift; rewrite !literal_rename;cbn [maxRankLiteral];lia.
  - change (maxRankLiteral ((G & A') !! fsucc j) <= R).
    pose proof (lookup_rank _ (G & A') (fsucc j)); cbn [context_rank] in H;lia.
Qed.


Lemma conversion_rank n G t A B a (P : @CertificateFor n G t A)
  (Q : CertificateFor G B (𝓤 a)) e HE R :
  transport_rank (raw P)<=R -> transport_rank (raw Q)<=R -> equality_rank e<=R ->
  transport_rank (raw (conversion_certificate P Q e HE))<=R.
Proof.
  intros HP HQ HE'.
  pose proof (packet_subject_rank _ _ _ _ P); pose proof (packet_type_rank _ _ _ _ P).
  pose proof (packet_subject_rank _ _ _ _ Q); pose proof (packet_type_rank _ _ _ _ Q).
  cbn [maxRankLiteral] in *; cbn [conversion_certificate raw transport_rank maximum fold_right]; lia.
Qed.

Lemma product_rank n G A B a b (PA : @CertificateFor n G A (𝓤 a))
  (PB : CertificateFor (G & A) B (𝓤 b)) R :
  Nat.max (S a) b<=R -> transport_rank (raw PA)<=R -> transport_rank (raw PB)<=R ->
  transport_rank (raw (product_certificate PA PB))<=R.
Proof.
  intros HG HA HB; pose proof (packet_subject_rank _ _ _ _ PA);
    pose proof (packet_subject_rank _ _ _ _ PB).
  cbn [product_certificate raw transport_rank maximum fold_right]; lia.
Qed.
Lemma lambda_rank n G A t B a (PA : @CertificateFor n G A (𝓤 a))
  (PB : CertificateFor (G & A) t B) R :
  transport_rank (raw PA)<=R -> transport_rank (raw PB)<=R ->
  transport_rank (raw (lambda_certificate PA PB))<=R.
Proof.
  intros HA HB; pose proof (packet_subject_rank _ _ _ _ PA);
    pose proof (packet_type_rank _ _ _ _ PA);
    pose proof (packet_subject_rank _ _ _ _ PB); pose proof (packet_type_rank _ _ _ _ PB).
  cbn [maxRankLiteral] in *; cbn [lambda_certificate raw transport_rank maximum fold_right]; lia.
Qed.
Lemma application_rank n G f u A B (PF : @CertificateFor n G f (Π A B))
  (PU : CertificateFor G u A) R :
  transport_rank (raw PF)<=R -> transport_rank (raw PU)<=R ->
  transport_rank (raw (application_certificate PF PU))<=R.
Proof.
  intros HF HU; pose proof (packet_subject_rank _ _ _ _ PF);
    pose proof (packet_type_rank _ _ _ _ PF); pose proof (packet_subject_rank _ _ _ _ PU).
  cbn [maxRankLiteral] in *; cbn [application_certificate raw transport_rank maximum fold_right]; lia.
Qed.

Lemma beta_rank n G Ann body C u A T a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) d HD e HE R :
  context_rank G<=R -> transport_rank (raw PA)<=R -> transport_rank (raw PB)<=R ->
  transport_rank (raw PU)<=R -> transport_rank (raw PC)<=R ->
  equality_rank d<=R -> equality_rank e<=R ->
  transport_rank (raw (beta_packet PA PB PU PC d HD e HE))<=R.
Proof.
  intros HG HA HB HU HC HD' HE'; unfold beta_packet.
  apply conversion_rank; [|exact HC|exact HE'].
  apply substitution_packet_rank; [exact HG|exact HB|].
  apply conversion_rank; assumption.
Qed.

End CertificateStructureRanks.
Print Assumptions CertificateStructureRanks.allowance_bound.
Print Assumptions CertificateStructureRanks.transport_replace.
Print Assumptions CertificateStructureRanks.beta_rank.
