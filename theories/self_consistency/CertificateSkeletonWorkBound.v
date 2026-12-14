(** Whole instruction work bound for arbitrary raw inputs. This includes
    failed branches. No native type/rank coherence is used by this estimate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificateStructureMass
  CertificateTypingSkeleton CertificateTraversalCost CertificateSkeletonPackets CertificateSkeletonViews CertificateSkeletonTransport
  CertificateSkeletonPacketCost CertificateSkeletonEndpointCost CertificateSkeletonRawBounds
  CertificateSkeletonExecution CertificateSkeletonWorkEnvelope CertificateSkeletonOutputBound CertificateParallelTraces.

Module CertificateSkeletonWorkBound.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass CertificateStructureMass.CertificateStructureMass
  CertificateTypingSkeleton.CertificateTypingSkeleton CertificateTraversalCost.CertificateTraversalCost
  CertificateSkeletonViews.CertificateSkeletonViews CertificateSkeletonTransport.CertificateSkeletonTransport
  CertificateSkeletonPacketCost.CertificateSkeletonPacketCost CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost
  CertificateSkeletonRawBounds.CertificateSkeletonRawBounds CertificateSkeletonExecution.CertificateSkeletonExecution
  CertificateSkeletonWorkEnvelope.CertificateSkeletonWorkEnvelope CertificateSkeletonOutputBound.CertificateSkeletonOutputBound
  CertificateParallelTraces.CertificateParallelTraces.
Import CertificateSkeletonExecution.CertificateSkeletonExecution.

Lemma endpoints_coarse n (s : instruction n) K X :
  nodes (source s)<=K -> nodes (source s)<=X -> 2^K<=X ->
  snd (endpoints s)<=2*(4+subst_charge X)*X.
Proof.
  intros HK HS HX; eapply Nat.le_trans; [apply endpoints_work,HK|].
  pose proof (instruction_weight _ s) as HW; pose proof (subst_charge_mono _ _ HX) as HM.
  eapply Nat.le_trans with (m:=(4+subst_charge X)*(2*X)); [apply Nat.mul_le_mono; lia|nia].
Qed.

Lemma call_bounds n (s : instruction n) G p M K X :
  context_mass G+nodes (source s)+structure_mass p<=M -> nodes (source s)<=K ->
  snd (run s G p)<=envelope (weight s) (M+2^K+64) ->
  envelope (weight s) (M+2^K+64)<=X ->
  snd (run s G p)<=X /\ forall q,fst (run s G p)=Some q -> structure_mass q<=X.
Proof.
  intros HM HK HW HX; split; [lia|]. intros q E; rewrite run_value in E.
  eapply Nat.le_trans; [exact (visit_mass _ s G p q M K HM HK E)|exact HX].
Qed.

Ltac finish_work := eapply Nat.le_trans; [|apply local_work_bound]; unfold local_work; lia.

Theorem run_work n (s : instruction n) : forall G p M K,
  context_mass G+nodes (source s)+structure_mass p<=M -> nodes (source s)<=K ->
  snd (run s G p)<=envelope (weight s) (M+2^K+64).
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G p M K HM HK; cbn [source nodes] in HM,HK.
  - cbn [run build1 snd]; pose proof (strip_work _ p).
    pose proof (envelope_inflation (weight (Stay t)) (M+2^K+64)); lia.
  - set (C:=M+2^K+64); set (X:=envelope (weight a+weight b) C).
    pose proof (envelope_inflation (weight a+weight b) C) as HX; fold X in HX; unfold C in HX.
    pose proof (endpoints_coarse _ a K X ltac:(lia) ltac:(lia) ltac:(lia)) as WA.
    pose proof (endpoints_coarse _ b K X ltac:(lia) ltac:(lia) ltac:(lia)) as WB.
    pose proof (type_work _ p X ltac:(lia)) as WT.
    assert (WV : snd (product_run p)<=X+1) by (cbn [product_run build1 snd];pose proof (head_work _ p);lia).
    change (snd (run (Product a b) G p)<=advance X).
    cbn [run]; rewrite !endpoints_value,product_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|] eqn:EC,(product_fields p) as [[i [j [pa pb]]]|] eqn:EP;
      cbn [snd]; try finish_work.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (product_fields_mass _ _ _ _ _ _ EP) as MP.
    destruct (call_bounds _ a G pa M K X ltac:(lia) ltac:(lia)
      (IHa G pa M K ltac:(lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQA MQA].
    destruct (call_bounds _ b (G & source a) pb M K X ltac:(cbn [context_mass];lia) ltac:(lia)
      (IHb (G & source a) pb M K ltac:(cbn [context_mass];lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQB MQB].
    destruct (run a G pa) as [[qa|] ca] eqn:EA,(run b (G & source a) pb) as [[qb|] cb] eqn:EB;
      cbn [fst snd] in *; try finish_work.
    specialize (MQB qb eq_refl).
    pose proof (endpoint_size _ a K ltac:(lia)) as TA.
    pose proof (change_binder_work _ G (source a) (target a) i pa qb X
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MQB) as WC.
    pose proof (packet_work_mono X (8*(X+1)) ltac:(lia)); pose proof (strip_work _ pc); finish_work.
  - set (C:=M+2^K+64); set (X:=envelope (weight a+weight b) C).
    pose proof (envelope_inflation (weight a+weight b) C) as HX; fold X in HX; unfold C in HX.
    pose proof (endpoints_coarse _ a K X ltac:(lia) ltac:(lia) ltac:(lia)) as WA.
    pose proof (endpoints_coarse _ b K X ltac:(lia) ltac:(lia) ltac:(lia)) as WB.
    pose proof (type_work _ p X ltac:(lia)) as WT.
    assert (WV : snd (lambda_run p)<=X+1) by (cbn [lambda_run build1 snd];pose proof (head_work _ p);lia).
    change (snd (run (Lambda a b) G p)<=advance X).
    cbn [run]; rewrite !endpoints_value,lambda_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|] eqn:EC,(lambda_fields p) as [[i [C0 [pa pb]]]|] eqn:EP;
      cbn [snd]; try finish_work.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (lambda_fields_mass _ _ _ _ _ _ EP) as MP.
    destruct (call_bounds _ a G pa M K X ltac:(lia) ltac:(lia)
      (IHa G pa M K ltac:(lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQA MQA].
    destruct (call_bounds _ b (G & source a) pb M K X ltac:(cbn [context_mass];lia) ltac:(lia)
      (IHb (G & source a) pb M K ltac:(cbn [context_mass];lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQB MQB].
    destruct (run a G pa) as [[qa|] ca] eqn:EA,(run b (G & source a) pb) as [[qb|] cb] eqn:EB;
      cbn [fst snd] in *; try finish_work.
    specialize (MQB qb eq_refl).
    pose proof (endpoint_size _ a K ltac:(lia)) as TA.
    pose proof (change_binder_work _ G (source a) (target a) i pa qb X
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MQB) as WC.
    pose proof (packet_work_mono X (8*(X+1)) ltac:(lia)); pose proof (strip_work _ pc); finish_work.
  - set (C:=M+2^K+64); set (X:=envelope (weight f+weight u) C).
    pose proof (envelope_inflation (weight f+weight u) C) as HX; fold X in HX; unfold C in HX.
    pose proof (endpoints_coarse _ f K X ltac:(lia) ltac:(lia) ltac:(lia)) as WF.
    pose proof (endpoints_coarse _ u K X ltac:(lia) ltac:(lia) ltac:(lia)) as WU.
    pose proof (type_work _ p X ltac:(lia)) as WT.
    assert (WV : snd (application_run p)<=X+1) by (cbn [application_run build1 snd];pose proof (head_work _ p);lia).
    change (snd (run (Application f u) G p)<=advance X).
    cbn [run]; rewrite !endpoints_value,application_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|] eqn:EC,(application_fields p) as [[A [B [pf pu]]]|] eqn:EP;
      cbn [snd]; try finish_work.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (application_fields_mass _ _ _ _ _ _ EP) as MP.
    destruct (call_bounds _ f G pf M K X ltac:(lia) ltac:(lia)
      (IHf G pf M K ltac:(lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQF MQF].
    destruct (call_bounds _ u G pu M K X ltac:(lia) ltac:(lia)
      (IHu G pu M K ltac:(lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQU MQU].
    destruct (run f G pf) as [[qf|] cf] eqn:EF,(run u G pu) as [[qu|] cu] eqn:EU;
      cbn [fst snd] in *; try finish_work.
    pose proof (endpoint_size _ u K ltac:(lia)) as TU.
    pose proof (subst_work _ B (target u) X ltac:(lia) ltac:(lia)); pose proof (strip_work _ pc); finish_work.
  - set (C:=M+2^K+64); set (X:=envelope (weight b+weight u) C).
    pose proof (envelope_inflation (weight b+weight u) C) as HX; fold X in HX; unfold C in HX.
    pose proof (endpoints_coarse _ b K X ltac:(lia) ltac:(lia) ltac:(lia)) as WB.
    pose proof (endpoints_coarse _ u K X ltac:(lia) ltac:(lia) ltac:(lia)) as WU.
    pose proof (type_work _ p X ltac:(lia)) as WT.
    assert (WV : snd (application_run p)<=X+1) by (cbn [application_run build1 snd];pose proof (head_work _ p);lia).
    eapply Nat.le_trans with (m:=advance X); [|change (envelope (S (weight b+weight u)) C<=
      envelope (weight (Beta Ann b u)) C);apply envelope_mono;cbn [weight];lia].
    cbn [run]; rewrite !endpoints_value,application_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|] eqn:EC,(application_fields p) as [[A [B [pf pu]]]|] eqn:EP;
      cbn [snd]; try finish_work.
    pose proof (stored_mass _ _ _ _ EC) as MC; pose proof (application_fields_mass _ _ _ _ _ _ EP) as MP.
    assert (WL : snd (lambda_run pf)<=X+1) by (cbn [lambda_run build1 snd];pose proof (head_work _ pf);lia).
    rewrite lambda_value; destruct (lambda_fields pf) as [[i [C0 [pa pb]]]|] eqn:EL; cbn [snd]; try finish_work.
    pose proof (lambda_fields_mass _ _ _ _ _ _ EL) as ML.
    destruct (call_bounds _ b (G & Ann) pb M K X ltac:(cbn [context_mass];lia) ltac:(lia)
      (IHb (G & Ann) pb M K ltac:(cbn [context_mass];lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQB MQB].
    destruct (call_bounds _ u G pu M K X ltac:(lia) ltac:(lia)
      (IHu G pu M K ltac:(lia) ltac:(lia)) ltac:(apply envelope_mono;lia)) as [WQU MQU].
    destruct (run b (G & Ann) pb) as [[qb|] cb] eqn:EB,(run u G pu) as [[qu|] cu] eqn:EU;
      cbn [fst snd] in *; try finish_work.
    specialize (MQB qb eq_refl); specialize (MQU qu eq_refl).
    pose proof (endpoint_size _ b K ltac:(lia)) as TB; pose proof (endpoint_size _ u K ltac:(lia)) as TU.
    pose proof (strip_work _ pa) as WPA; pose proof (strip_work _ pc) as WPC.
    pose proof (subst_work _ (target b) (target u) X ltac:(lia) ltac:(lia)) as WS.
    pose proof (subst_work _ C0 (target u) X ltac:(lia) ltac:(lia)) as WC.
    pose proof (substitute_work _ G (target u) qb
      (CertificateSkeletonPackets.convert (target u) A Ann i qu (fst (strip_run pa))) (8*(X+1))
      ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(rewrite strip_value;cbn [CertificateSkeletonPackets.convert structure_mass];rewrite strip_structure;lia)) as WP.
    finish_work.
Qed.

End CertificateSkeletonWorkBound.
Print Assumptions CertificateSkeletonWorkBound.run_work.
