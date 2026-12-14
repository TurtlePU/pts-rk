(** Costed skeleton packet operations reuse the original instrumented workers
    on explicitly stripped inputs and a small placeholder equality. Stripping
    before and after is counted; no old conversion interior is traversed. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateMass CertificateTraversalCost CertificatePacketCost
  CertificateWorkEnvelope CertificateStructureMass CertificateTypingSkeleton
  CertificateSkeletonSubstitution CertificateSkeletonPackets.

Module CertificateSkeletonPacketCost.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass
  CertificateTraversalCost.CertificateTraversalCost CertificatePacketCost.CertificatePacketCost
  CertificateStructureMass.CertificateStructureMass CertificateTypingSkeleton.CertificateTypingSkeleton.

Fixpoint strip_run {n} (p : Certificate n) : Certificate n * nat :=
  match p with
  | SortRule a=>(SortRule a,1)
  | VariableRule i A=>(VariableRule i A,1)
  | ProductRule A B a b p q=>build2 (ProductRule A B a b) (strip_run p) (strip_run q)
  | AbstractionRule A t B a p q=>build2 (AbstractionRule A t B a) (strip_run p) (strip_run q)
  | ApplicationRule t u A B p q=>build2 (ApplicationRule t u A B) (strip_run p) (strip_run q)
  | ConversionRule t A B a p q _=>build2 (fun p q=>ConversionRule t A B a p q (Refl A)) (strip_run p) (strip_run q)
  end.
Lemma strip_value n (p : Certificate n) : fst (strip_run p)=strip p.
Proof. induction p; cbn [strip_run strip build2 fst]; congruence. Qed.
Lemma strip_work n (p : Certificate n) : snd (strip_run p)<=structure_mass p.
Proof. induction p; cbn [strip_run build2 snd structure_mass]; lia. Qed.

Definition substitute_run {n} (G : Ctx nat n) u p q :=
  let pr:=strip_run p in let qr:=strip_run q in
  let r:=substitution_run G (fst pr) (fst qr) u in let out:=strip_run (fst r) in
  (fst out,3+snd pr+snd qr+snd r+snd out).
Definition change_binder_run {n} (G : Ctx nat n) A A' a pA p :=
  let ar:=strip_run pA in let pr:=strip_run p in
  let r:=binder_run G A A' a (fst ar) (Refl A) (fst pr) in let out:=strip_run (fst r) in
  (fst out,3+snd ar+snd pr+snd r+snd out).

Lemma substitution_data_strip n (G : Ctx nat n) p q u :
  strip (substitution_data G p q u)=CertificateSkeletonPackets.substitute G u (strip p) (strip q).
Proof.
  unfold CertificateSkeletonPackets.substitute,substitution_data.
  rewrite CertificateSkeletonSubstitution.replace_ignores_equalities.
  symmetry; apply CertificateSkeletonSubstitution.replace_agreement.
  intro i; dependent elimination i; reflexivity.
Qed.
Lemma binder_data_strip n (G : Ctx nat n) A A' a pA e p :
  strip (binder_data G A A' a pA e p)=CertificateSkeletonPackets.binder G A A' a (strip pA) (strip p).
Proof.
  unfold CertificateSkeletonPackets.binder,binder_data.
  rewrite CertificateSkeletonSubstitution.replace_ignores_equalities.
  symmetry; apply CertificateSkeletonSubstitution.replace_agreement.
  intro i; dependent elimination i; cbn [fin_match binder_atom strip CertificateSkeletonPackets.convert];
    rewrite ?strip_rename; reflexivity.
Qed.

Theorem substitute_value n (G : Ctx nat n) u p q :
  fst (substitute_run G u p q)=CertificateSkeletonPackets.substitute G u (strip p) (strip q).
Proof.
  unfold substitute_run; cbn [fst]; rewrite !strip_value,substitution_value,
    substitution_data_strip,!strip_idempotent; reflexivity.
Qed.
Theorem change_binder_value n (G : Ctx nat n) A A' a pA p :
  fst (change_binder_run G A A' a pA p)=CertificateSkeletonPackets.binder G A A' a (strip pA) (strip p).
Proof.
  unfold change_binder_run; cbn [fst]; rewrite !strip_value,binder_value,
    binder_data_strip,!strip_idempotent; reflexivity.
Qed.

Lemma substitution_data_mass n (G : Ctx nat n) p q u :
  certificate_mass (substitution_data G p q u)<=certificate_mass p*
    (certificate_mass q+context_mass G+3+S (nodes u)*certificate_mass p).
Proof.
  unfold substitution_data.
  replace (certificate_mass q+context_mass G+3) with (certificate_mass q+context_mass G+1+2) by lia.
  apply certificate_replace_mass; [lia| |].
  - intro i; dependent elimination i; cbn [fin_match nodes]; lia.
  - intro i; dependent elimination i as [fzero|fsucc i].
    + cbn [fin_match]; lia.
    + change (S (nodes (G !! i))<=certificate_mass q+context_mass G+1).
      pose proof (lookup_nodes _ G i); lia.
Qed.
Lemma binder_data_mass n (G : Ctx nat n) A A' a pA e p :
  certificate_mass (binder_data G A A' a pA e p)<=certificate_mass p*
    (context_mass G+3*nodes A+3*nodes A'+certificate_mass pA+equality_mass e+12+certificate_mass p).
Proof.
  unfold binder_data.
  eapply Nat.le_trans with (m:=certificate_mass p*
    ((context_mass G+3*nodes A+3*nodes A'+certificate_mass pA+equality_mass e+10)+2+1*certificate_mass p)).
  - apply certificate_replace_mass; [lia|intro i; reflexivity|].
    intro i; dependent elimination i as [fzero|fsucc i].
    + cbn [fin_match binder_atom certificate_mass equality_mass nodes];
        rewrite certificate_rename_mass,equality_rename_mass; unfold shift; rewrite !nodes_rename;
        cbn [equality_mass]; lia.
    + change (S (nodes ((G & A') !! fsucc i))<=
        context_mass G+3*nodes A+3*nodes A'+certificate_mass pA+equality_mass e+10).
      pose proof (lookup_nodes _ (G & A') (fsucc i));
        cbn [context_mass] in H; lia.
  - lia.
Qed.

Definition packet_mass M := (16*(M+1))^4.
Definition packet_work M := 3+2*M+CertificateWorkEnvelope.worker_work (2*M+2)+packet_mass M.

Theorem substitute_work n (G : Ctx nat n) u p q M :
  context_mass G<=M -> nodes u<=M -> structure_mass p<=M -> structure_mass q<=M ->
  snd (substitute_run G u p q)<=packet_work M.
Proof.
  intros HG HU HP HQ.
  pose proof (strip_work _ p) as WP; pose proof (strip_work _ q) as WQ.
  pose proof (strip_mass _ p) as MP; pose proof (strip_mass _ q) as MQ.
  pose proof (CertificateWorkEnvelope.substitution_envelope_data _ G (strip p) (strip q) u (2*M+2)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as WR.
  pose proof (strip_work _ (substitution_data G (strip p) (strip q) u)) as WO.
  pose proof (full_mass _ (substitution_data G (strip p) (strip q) u)) as MO.
  pose proof (substitution_data_mass _ G (strip p) (strip q) u) as MR.
  assert (MM : certificate_mass (substitution_data G (strip p) (strip q) u)<=packet_mass M).
  { eapply Nat.le_trans; [exact MR|].
    eapply Nat.le_trans with (m:=2*M*(2*M+M+3+(M+1)*(2*M))).
    - apply Nat.mul_le_mono; [lia|].
      apply Nat.add_le_mono; [lia|apply Nat.mul_le_mono; lia].
    - clear; unfold packet_mass; cbn [Nat.pow]; nia. }
  unfold substitute_run; cbn [snd]; rewrite !strip_value,substitution_value.
  unfold packet_work; lia.
Qed.

Theorem change_binder_work n (G : Ctx nat n) A A' a pA p M :
  context_mass G<=M -> nodes A<=M -> nodes A'<=M -> structure_mass pA<=M -> structure_mass p<=M ->
  snd (change_binder_run G A A' a pA p)<=packet_work M.
Proof.
  intros HG HA HA' HPA HP.
  pose proof (strip_work _ pA) as WA; pose proof (strip_work _ p) as WP.
  pose proof (strip_mass _ pA) as MA; pose proof (strip_mass _ p) as MP.
  pose proof (CertificateWorkEnvelope.binder_envelope _ G A A' a (strip pA) (Refl A) (strip p) (2*M+2)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn [equality_mass];lia) ltac:(lia)) as WR.
  pose proof (strip_work _ (binder_data G A A' a (strip pA) (Refl A) (strip p))) as WO.
  pose proof (full_mass _ (binder_data G A A' a (strip pA) (Refl A) (strip p))) as MO.
  pose proof (binder_data_mass _ G A A' a (strip pA) (Refl A) (strip p)) as MR.
  assert (MM : certificate_mass (binder_data G A A' a (strip pA) (Refl A) (strip p))<=packet_mass M).
  { eapply Nat.le_trans; [exact MR|].
    eapply Nat.le_trans with (m:=2*M*(12*M+13)).
    - cbn [equality_mass]; apply Nat.mul_le_mono; lia.
    - clear; unfold packet_mass; cbn [Nat.pow]; nia. }
  unfold change_binder_run; cbn [snd]; rewrite !strip_value,binder_value.
  unfold packet_work; lia.
Qed.

End CertificateSkeletonPacketCost.
Print Assumptions CertificateSkeletonPacketCost.substitute_value.
Print Assumptions CertificateSkeletonPacketCost.change_binder_value.
Print Assumptions CertificateSkeletonPacketCost.substitute_work.
Print Assumptions CertificateSkeletonPacketCost.change_binder_work.
