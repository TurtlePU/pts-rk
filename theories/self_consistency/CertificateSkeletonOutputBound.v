(** Uniform size bound for raw skeleton transport, without an accepted
    certificate, a rank-coherence theorem, or successful normalization. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateStructureMass CertificateTypingSkeleton CertificateSkeletonPackets
  CertificateSkeletonViews CertificateSkeletonTransport CertificateSkeletonEndpointCost
  CertificateSkeletonRawBounds CertificateSkeletonWorkEnvelope CertificateParallelTraces.

Module CertificateSkeletonOutputBound.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateSkeletonPackets.CertificateSkeletonPackets CertificateSkeletonViews.CertificateSkeletonViews
  CertificateSkeletonTransport.CertificateSkeletonTransport CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost
  CertificateSkeletonRawBounds.CertificateSkeletonRawBounds CertificateSkeletonWorkEnvelope.CertificateSkeletonWorkEnvelope
  CertificateParallelTraces.CertificateParallelTraces.

Lemma binder_local n (G : Ctx nat n) A A' a pA p X :
  context_mass G<=X -> nodes A<=X -> nodes A'<=X -> structure_mass pA<=X -> structure_mass p<=X ->
  structure_mass (binder G A A' a pA p)<=X*(9*X+12).
Proof.
  intros; eapply Nat.le_trans; [apply binder_mass|].
  apply Nat.mul_le_mono; lia.
Qed.

Theorem visit_mass n (s : instruction n) : forall G p q M K,
  context_mass G+nodes (source s)+structure_mass p<=M -> nodes (source s)<=K ->
  visit s G p=Some q -> structure_mass q<=envelope (weight s) (M+2^K+64).
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G p q M K HM HK;
    cbn [source nodes] in HM,HK; cbn [visit].
  - intro E; injection E as <-; rewrite strip_structure.
    pose proof (envelope_inflation (weight (Stay t)) (M+2^K+64)); lia.
  - destruct (stored p) as [[r pc]|] eqn:EC,
      (product_fields p) as [[i [j [pa pb]]]|] eqn:EP; try discriminate.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (product_fields_mass _ _ _ _ _ _ EP) as MP.
    destruct (visit a G pa) as [qa|] eqn:EA,(visit b (G & source a) pb) as [qb|] eqn:EB; try discriminate.
    intro E; injection E as <-.
    specialize (IHa G pa qa M K ltac:(lia) ltac:(lia) EA).
    specialize (IHb (G & source a) pb qb M K ltac:(cbn [context_mass];lia) ltac:(lia) EB).
    set (C:=M+2^K+64); set (X:=envelope (weight a+weight b) C).
    assert (HX : C<=X) by apply envelope_inflation.
    assert (MA : structure_mass qa<=X) by (eapply Nat.le_trans; [exact IHa|apply envelope_mono;lia]).
    assert (MB : structure_mass qb<=X) by (eapply Nat.le_trans; [exact IHb|apply envelope_mono;lia]).
    pose proof (endpoint_size _ a K ltac:(lia)) as TA; pose proof (endpoint_size _ b K ltac:(lia)) as TB.
    assert (T : nodes (type p)<=X^2) by
      (eapply Nat.le_trans; [apply type_size|apply Nat.pow_le_mono_l;unfold C in HX;lia]).
    assert (BB : structure_mass (binder G (source a) (target a) i (strip pa) qb)<=X*(9*X+12)).
    { apply binder_local; rewrite ?strip_structure; unfold C in HX; lia. }
    change (structure_mass (convert (Π (target a) (target b)) (𝓤 (Nat.max (S i) j)) (type p) r
      (ProductRule (target a) (target b) i j qa (binder G (source a) (target a) i (strip pa) qb)) (strip pc))<=advance X).
    cbn [convert structure_mass nodes]; rewrite strip_structure.
    unfold advance; unfold C in HX; cbn [Nat.pow] in T|-*; nia.
  - destruct (stored p) as [[r pc]|] eqn:EC,
      (lambda_fields p) as [[i [C0 [pa pb]]]|] eqn:EP; try discriminate.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (lambda_fields_mass _ _ _ _ _ _ EP) as MP.
    destruct (visit a G pa) as [qa|] eqn:EA,(visit b (G & source a) pb) as [qb|] eqn:EB; try discriminate.
    intro E; injection E as <-.
    specialize (IHa G pa qa M K ltac:(lia) ltac:(lia) EA).
    specialize (IHb (G & source a) pb qb M K ltac:(cbn [context_mass];lia) ltac:(lia) EB).
    set (C:=M+2^K+64); set (X:=envelope (weight a+weight b) C).
    assert (HX : C<=X) by apply envelope_inflation.
    assert (MA : structure_mass qa<=X) by (eapply Nat.le_trans; [exact IHa|apply envelope_mono;lia]).
    assert (MB : structure_mass qb<=X) by (eapply Nat.le_trans; [exact IHb|apply envelope_mono;lia]).
    pose proof (endpoint_size _ a K ltac:(lia)) as TA; pose proof (endpoint_size _ b K ltac:(lia)) as TB.
    assert (T : nodes (type p)<=X^2) by
      (eapply Nat.le_trans; [apply type_size|apply Nat.pow_le_mono_l;unfold C in HX;lia]).
    assert (BB : structure_mass (binder G (source a) (target a) i (strip pa) qb)<=X*(9*X+12)).
    { apply binder_local; rewrite ?strip_structure; unfold C in HX; lia. }
    change (structure_mass (convert (lam (target a) (target b)) (Π (target a) C0) (type p) r
      (AbstractionRule (target a) (target b) C0 i qa (binder G (source a) (target a) i (strip pa) qb)) (strip pc))<=advance X).
    cbn [convert structure_mass nodes]; rewrite strip_structure.
    unfold advance; unfold C in HX; cbn [Nat.pow] in T|-*; nia.
  - destruct (stored p) as [[r pc]|] eqn:EC,
      (application_fields p) as [[A [B [pf pu]]]|] eqn:EP; try discriminate.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (application_fields_mass _ _ _ _ _ _ EP) as MP.
    destruct (visit f G pf) as [qf|] eqn:EF,(visit u G pu) as [qu|] eqn:EU; try discriminate.
    intro E; injection E as <-.
    specialize (IHf G pf qf M K ltac:(lia) ltac:(lia) EF).
    specialize (IHu G pu qu M K ltac:(lia) ltac:(lia) EU).
    set (C:=M+2^K+64); set (X:=envelope (weight f+weight u) C).
    assert (HX : C<=X) by apply envelope_inflation.
    assert (MF : structure_mass qf<=X) by (eapply Nat.le_trans; [exact IHf|apply envelope_mono;lia]).
    assert (MU : structure_mass qu<=X) by (eapply Nat.le_trans; [exact IHu|apply envelope_mono;lia]).
    pose proof (endpoint_size _ f K ltac:(lia)) as TF; pose proof (endpoint_size _ u K ltac:(lia)) as TU.
    assert (T : nodes (type p)<=X^2) by
      (eapply Nat.le_trans; [apply type_size|apply Nat.pow_le_mono_l;unfold C in HX;lia]).
    assert (BS : nodes (B ◁ target u)<=X^2).
    { eapply Nat.le_trans; [apply nodes_subst|].
      replace (X^2) with (X*X) by (cbn [Nat.pow]; lia); apply Nat.mul_le_mono; unfold C in HX; lia. }
    change (structure_mass (convert (app (target f) (target u)) (B ◁ target u) (type p) r
      (ApplicationRule (target f) (target u) A B qf qu) (strip pc))<=advance X).
    cbn [convert structure_mass nodes]; rewrite strip_structure.
    unfold advance; unfold C in HX; cbn [Nat.pow] in T,BS|-*; nia.
  - destruct (stored p) as [[r pc]|] eqn:EC,
      (application_fields p) as [[A [B [pf pu]]]|] eqn:EP; try discriminate.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (application_fields_mass _ _ _ _ _ _ EP) as MP.
    destruct (lambda_fields pf) as [[i [C0 [pa pb]]]|] eqn:EL; try discriminate.
    pose proof (lambda_fields_mass _ _ _ _ _ _ EL) as ML.
    destruct (visit b (G & Ann) pb) as [qb|] eqn:EB,(visit u G pu) as [qu|] eqn:EU; try discriminate.
    intro E; injection E as <-.
    specialize (IHb (G & Ann) pb qb M K ltac:(cbn [context_mass];lia) ltac:(lia) EB).
    specialize (IHu G pu qu M K ltac:(lia) ltac:(lia) EU).
    set (C:=M+2^K+64); set (X:=envelope (weight b+weight u) C).
    assert (HX : C<=X) by apply envelope_inflation.
    assert (MB : structure_mass qb<=X) by (eapply Nat.le_trans; [exact IHb|apply envelope_mono;lia]).
    assert (MU : structure_mass qu<=X) by (eapply Nat.le_trans; [exact IHu|apply envelope_mono;lia]).
    pose proof (endpoint_size _ b K ltac:(lia)) as TB; pose proof (endpoint_size _ u K ltac:(lia)) as TU.
    assert (T : nodes (type p)<=X^2) by
      (eapply Nat.le_trans; [apply type_size|apply Nat.pow_le_mono_l;unfold C in HX;lia]).
    assert (BS : nodes (target b ◁ target u)<=X^2).
    { eapply Nat.le_trans; [apply nodes_subst|].
      replace (X^2) with (X*X) by (cbn [Nat.pow]; lia); apply Nat.mul_le_mono; unfold C in HX; lia. }
    assert (CS : nodes (C0 ◁ target u)<=X^2).
    { eapply Nat.le_trans; [apply nodes_subst|].
      replace (X^2) with (X*X) by (cbn [Nat.pow]; lia); apply Nat.mul_le_mono; unfold C in HX; lia. }
    assert (QA : structure_mass (convert (target u) A Ann i qu (strip pa))<=1+5*X).
    { cbn [convert structure_mass]; rewrite strip_structure; unfold C in HX; lia. }
    assert (SUB : structure_mass (substitute G (target u) qb (convert (target u) A Ann i qu (strip pa)))
      <=X*(6*X+4+(X+1)*X)).
    { eapply Nat.le_trans; [apply substitute_mass|].
      apply Nat.mul_le_mono; [exact MB|].
      apply Nat.add_le_mono; [unfold C in HX;lia|apply Nat.mul_le_mono;unfold C in HX;lia]. }
    eapply Nat.le_trans with (m:=advance X).
    + cbn [convert structure_mass]; rewrite strip_structure.
      unfold advance; unfold C in HX; cbn [Nat.pow] in T,BS,CS|-*; nia.
    + change (envelope (S (weight b+weight u)) C<=envelope (weight (Beta Ann b u)) C).
      apply envelope_mono; cbn [weight]; lia.
Qed.

End CertificateSkeletonOutputBound.
Print Assumptions CertificateSkeletonOutputBound.visit_mass.
