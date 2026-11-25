(** Raw size and closure facts for actual skeleton transport. No checker,
    conversion, rank-safety or endpoint-profile premise is used here. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateMass CertificateStructureMass CertificateTypingSkeleton
  CertificateSkeletonSubstitution CertificateSkeletonPackets CertificateSkeletonViews
  CertificateSkeletonTransport CertificateSkeletonEndpointCost CertificateParallelTraces.

Module CertificateSkeletonRawBounds.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateSkeletonPackets.CertificateSkeletonPackets CertificateSkeletonViews.CertificateSkeletonViews
  CertificateSkeletonTransport.CertificateSkeletonTransport CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost
  CertificateParallelTraces.CertificateParallelTraces.

Lemma product_fields_mass n (p : Certificate n) a b pa pb :
  product_fields p=Some (a,(b,(pa,pb))) -> structure_mass pa+structure_mass pb<=structure_mass p.
Proof.
  pose proof (head_mass _ p); unfold product_fields; destruct (head p);
    intro E; try discriminate; injection E as <- <- <- <-; cbn [structure_mass] in H; lia.
Qed.
Lemma lambda_fields_mass n (p : Certificate n) a C pa pb :
  lambda_fields p=Some (a,(C,(pa,pb))) -> nodes C+structure_mass pa+structure_mass pb<=structure_mass p.
Proof.
  pose proof (head_mass _ p); unfold lambda_fields; destruct (head p);
    intro E; try discriminate; injection E as <- <- <- <-; cbn [structure_mass] in H; lia.
Qed.
Lemma application_fields_mass n (p : Certificate n) A B pf pu :
  application_fields p=Some (A,(B,(pf,pu))) -> nodes A+nodes B+structure_mass pf+structure_mass pu<=structure_mass p.
Proof.
  pose proof (head_mass _ p); unfold application_fields; destruct (head p);
    intro E; try discriminate; injection E as <- <- <- <-; cbn [structure_mass] in H; lia.
Qed.

Lemma substitute_mass n (G : Ctx nat n) u p q :
  structure_mass (substitute G u p q)<=structure_mass p*
    (structure_mass q+context_mass G+3+S (nodes u)*structure_mass p).
Proof.
  unfold substitute; replace (structure_mass q+context_mass G+3) with
    (structure_mass q+context_mass G+1+2) by lia.
  apply CertificateSkeletonSubstitution.replace_bound; [lia| |].
  - intro i; dependent elimination i; cbn [fin_match nodes]; lia.
  - intro i; dependent elimination i as [fzero|fsucc i].
    + cbn [fin_match]; lia.
    + change (S (nodes (G !! i))<=structure_mass q+context_mass G+1).
      pose proof (lookup_nodes _ G i); lia.
Qed.
Lemma binder_mass n (G : Ctx nat n) A A' a pA p :
  structure_mass (binder G A A' a pA p)<=structure_mass p*
    (context_mass G+3*nodes A+3*nodes A'+structure_mass pA+12+structure_mass p).
Proof.
  unfold binder.
  eapply Nat.le_trans with (m:=structure_mass p*
    ((context_mass G+3*nodes A+3*nodes A'+structure_mass pA+10)+2+1*structure_mass p)).
  - apply CertificateSkeletonSubstitution.replace_bound; [lia|intro i; reflexivity|].
    intro i; dependent elimination i as [fzero|fsucc i].
    + cbn [fin_match convert structure_mass nodes]; rewrite structure_rename;
        unfold shift; rewrite !nodes_rename; lia.
    + change (S (nodes ((G & A') !! fsucc i))<=
        context_mass G+3*nodes A+3*nodes A'+structure_mass pA+10).
      pose proof (lookup_nodes _ (G & A') (fsucc i)); cbn [context_mass] in H; lia.
  - lia.
Qed.

Lemma replace_closed n (p : Certificate n) m s qs :
  (forall i,strip (qs i)=qs i) ->
  strip (@CertificateSkeletonSubstitution.replace n p m s qs)=CertificateSkeletonSubstitution.replace p s qs.
Proof.
  intro H; assert (E : CertificateSkeletonSubstitution.replace p s qs=strip (replace_certificate p s qs)).
  { apply CertificateSkeletonSubstitution.replace_agreement; intro i; symmetry; apply H. }
  rewrite E,strip_idempotent; reflexivity.
Qed.
Lemma substitute_closed n (G : Ctx nat n) u p q : strip q=q ->
  strip (substitute G u p q)=substitute G u p q.
Proof.
  intro H; unfold substitute; apply replace_closed.
  intro i; dependent elimination i; cbn [fin_match strip]; assumption || reflexivity.
Qed.
Lemma binder_closed n (G : Ctx nat n) A A' a pA p : strip pA=pA ->
  strip (binder G A A' a pA p)=binder G A A' a pA p.
Proof.
  intro H; unfold binder; apply replace_closed.
  intro i; dependent elimination i; cbn [fin_match convert strip]; try reflexivity.
  rewrite strip_rename,H; reflexivity.
Qed.

Theorem visit_closed n (s : instruction n) : forall G p q,
  visit s G p=Some q -> strip q=q.
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G p q; cbn [visit].
  - intro E; injection E as <-; apply strip_idempotent.
  - destruct (stored p) as [[r pc]|],(product_fields p) as [[i [j [pa pb]]]|]; try discriminate.
    destruct (visit a G pa) as [qa|] eqn:EA,(visit b (G & source a) pb) as [qb|] eqn:EB; try discriminate.
    intro E; injection E as <-; cbn [convert strip].
    rewrite (IHa _ _ _ EA),binder_closed,strip_idempotent; [reflexivity|apply strip_idempotent].
  - destruct (stored p) as [[r pc]|],(lambda_fields p) as [[i [C [pa pb]]]|]; try discriminate.
    destruct (visit a G pa) as [qa|] eqn:EA,(visit b (G & source a) pb) as [qb|] eqn:EB; try discriminate.
    intro E; injection E as <-; cbn [convert strip].
    rewrite (IHa _ _ _ EA),binder_closed,strip_idempotent; [reflexivity|apply strip_idempotent].
  - destruct (stored p) as [[r pc]|],(application_fields p) as [[A [B [pf pu]]]|]; try discriminate.
    destruct (visit f G pf) as [qf|] eqn:EF,(visit u G pu) as [qu|] eqn:EU; try discriminate.
    intro E; injection E as <-; cbn [convert strip].
    rewrite (IHf _ _ _ EF),(IHu _ _ _ EU),strip_idempotent; reflexivity.
  - destruct (stored p) as [[r pc]|],(application_fields p) as [[A [B [pf pu]]]|]; try discriminate.
    destruct (lambda_fields pf) as [[i [C [pa pb]]]|]; try discriminate.
    destruct (visit b (G & Ann) pb) as [qb|] eqn:EB,(visit u G pu) as [qu|] eqn:EU; try discriminate.
    intro E; injection E as <-; cbn [convert strip].
    rewrite substitute_closed,strip_idempotent; [reflexivity|].
    cbn [convert strip]; rewrite (IHu _ _ _ EU),strip_idempotent; reflexivity.
Qed.

End CertificateSkeletonRawBounds.
Print Assumptions CertificateSkeletonRawBounds.substitute_mass.
Print Assumptions CertificateSkeletonRawBounds.binder_mass.
Print Assumptions CertificateSkeletonRawBounds.visit_closed.
