(** A uniform polynomial envelope for the compiler's actual local workers.
    The parameter bounds data, including equality-substitution output. That
    output bound is supplied independently by the compiler mass theorem. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateRenaming CertificateEqualityOperations CertificateSubstitutionWork
  CertificateTraversalCost CertificateCongruenceCost CertificateEqualityCost
  CertificateEndpointCost CertificateLookupCost CertificatePacketCost CertificateProductCost.

Module CertificateWorkEnvelope.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateRenaming.CertificateRenaming CertificateEqualityOperations.CertificateEqualityOperations
  CertificateSubstitutionWork.CertificateSubstitutionWork CertificateTraversalCost.CertificateTraversalCost
  CertificateEqualityCost.CertificateEqualityCost CertificateEndpointCost.CertificateEndpointCost
  CertificateLookupCost.CertificateLookupCost CertificatePacketCost.CertificatePacketCost.

Definition worker_base M :=8*(M+1).
Definition worker_work M :=(128*64)*(worker_base M)^8.

Lemma power_order E i j : 1<=E -> i<=j -> E^i<=E^j.
Proof. intros;apply Nat.pow_le_mono_r;lia. Qed.
Lemma small_power M j : j<=8 -> (worker_base M)^j<=worker_work M.
Proof.
  intro Hj;unfold worker_work.
  eapply Nat.le_trans;[apply power_order;[unfold worker_base;lia|exact Hj]|].
  rewrite <- (Nat.mul_1_l ((worker_base M)^8)) at 1.
  apply Nat.mul_le_mono_r;lia.
Qed.
Lemma worker_positive M : 32<=worker_work M.
Proof.
  assert(1<=(worker_base M)^8)by(change(1^8<=(worker_base M)^8);apply Nat.pow_le_mono_l;unfold worker_base;lia).
  unfold worker_work;lia.
Qed.

Lemma substitution_envelope P K C M Q E :
  1<=E -> P<=E -> K<=E -> C<=E -> M<=E -> Q<=32*E^3 ->
  substitution_work P K C M Q<=(64*64)*E^6.
Proof.
  intros HE HP HK HC HM HQ.
  set(V:=M+(K+1)*P);set(F:=C+P*liftCharge K).
  assert(HV:V<=3*E^2)by(unfold V;cbn [Nat.pow];nia).
  assert(HF:F<=4*E^3).
  { unfold F,liftCharge;eapply Nat.le_trans with(m:=E+E*(E*(1+E)+1)).
    - repeat first[assumption|reflexivity|apply Nat.add_le_mono|apply Nat.mul_le_mono].
    - clear - HE;cbn [Nat.pow];nia. }
  assert(HL:lift_budget P K V F<=104*E^4).
  { unfold lift_budget;eapply Nat.le_trans with
      (m:=2+E*(4*E^3)+(E*E)*(1+E*E)+8*(1+3*E^2)*(3*E^2)).
    - repeat first[assumption|reflexivity|apply Nat.add_le_mono|apply Nat.mul_le_mono].
    - clear - HE;cbn [Nat.pow];nia. }
  unfold substitution_work;fold V F.
  eapply Nat.le_trans with(m:=8*(32*E^3+E*(104*E^4)+4*E^3+1)*E).
  - repeat first[assumption|reflexivity|apply Nat.add_le_mono|apply Nat.mul_le_mono].
  - clear - HE.
    pose proof(power_order E 4 6 HE ltac:(lia)).
    pose proof(power_order E 1 6 HE ltac:(lia)).
    cbn [Nat.pow] in *;nia.
Qed.

Lemma polynomial_absorb M j c : j<=8 -> c<=(128*64) ->
  c*(worker_base M)^j<=worker_work M.
Proof.
  intros Hj Hc;unfold worker_work;apply Nat.mul_le_mono;[exact Hc|].
  apply power_order;unfold worker_base;lia.
Qed.

Theorem rename_envelope n(p:Certificate n) M : certificate_mass p<=M ->
  snd(rename_certificate_run p (fun k=>(fsucc k,1)))<=worker_work M.
Proof.
  intro HP;eapply Nat.le_trans;[apply rename_certificate_work with(F:=1)(C:=1+M);[intro;reflexivity|lia]|].
  eapply Nat.le_trans with(m:=8*(worker_base M)^2);[unfold worker_base;cbn [Nat.pow];nia|].
  apply polynomial_absorb;lia.
Qed.
Theorem variable_envelope n(G:Ctx nat n)i M : context_mass G<=M ->
  snd(variable_run G i)<=worker_work M.
Proof.
  intro HG;eapply Nat.le_trans;[apply variable_work|].
  eapply Nat.le_trans with(m:=4*(worker_base M)^3);[apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold worker_base;lia|].
  apply polynomial_absorb;lia.
Qed.
Theorem subst_envelope n(t:Term nat(S n))u M : nodes t<=M -> nodes u<=M ->
  snd(substCosted t u)<=worker_work M.
Proof.
  intros HT HU;eapply Nat.le_trans;[apply subst_work_envelope with(M:=M);assumption|].
  eapply Nat.le_trans with(m:=4*(worker_base M)^4);[apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold worker_base;lia|].
  apply polynomial_absorb;lia.
Qed.
Theorem congruence_envelope n m k T L R(e:EqualityCode n)(f:EqualityCode m) M :
  equality_mass e<=M -> equality_mass f<=M ->
  snd(@CertificateCongruenceCost.combine_run n m k T L R e f)<=worker_work M.
Proof.
  intros HE HF;eapply Nat.le_trans;[apply CertificateCongruenceCost.combine_work with(M:=2*M);lia|].
  eapply Nat.le_trans with(m:=32*(worker_base M)^5);[apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold worker_base;lia|].
  apply polynomial_absorb;lia.
Qed.
Theorem substitution_envelope_data n(G:Ctx nat n)p q u M :
  context_mass G<=M -> certificate_mass p<=M -> certificate_mass q<=M -> nodes u<=M ->
  snd(substitution_run G p q u)<=worker_work M.
Proof.
  intros HG HP HQ HU;eapply Nat.le_trans;[apply substitution_work_bound|].
  eapply Nat.le_trans;[apply substitution_envelope with(E:=worker_base M);unfold worker_base;try lia|].
  - apply Nat.le_trans with(m:=4*(worker_base M)^3).
    + apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold worker_base;lia.
    + unfold worker_base;lia.
  - apply polynomial_absorb;lia.
Qed.
Theorem binder_envelope n(G:Ctx nat n)A A' a pA e p M :
  context_mass G<=M -> nodes A<=M -> nodes A'<=M ->
  certificate_mass pA<=M -> equality_mass e<=M -> certificate_mass p<=M ->
  snd(binder_run G A A' a pA e p)<=worker_work M.
Proof.
  intros HG HA HA' HPA HE HP.
  assert(HAtom:certificate_mass(binder_atom A A' a pA e)<=4+5*M).
  { unfold binder_atom;cbn [certificate_mass equality_mass nodes];
      rewrite !certificate_rename_mass,!equality_rename_mass;unfold shift;rewrite !nodes_rename;
      cbn [equality_mass];lia. }
  assert(HSetup:binder_setup_work A A' pA e<=32*(worker_base M)^2).
  { unfold binder_setup_work,worker_base;cbn [equality_mass Nat.pow];nia. }
  assert(HSub:substitution_work(certificate_mass p)1 1
    (certificate_mass(binder_atom A A' a pA e)+context_mass(G&A')+1)
    (4*(context_mass(G&A')+1)^3)<=(64*64)*(worker_base M)^6).
  { apply substitution_envelope;unfold worker_base;cbn [context_mass];try lia.
    eapply Nat.le_trans with(m:=4*(8*(M+1))^3);[apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia|lia]. }
  pose proof(binder_work_bound n G A A' a pA e p).
  pose proof(power_order (worker_base M) 2 8 ltac:(unfold worker_base;lia) ltac:(lia)).
  pose proof(power_order (worker_base M) 6 8 ltac:(unfold worker_base;lia) ltac:(lia)).
  unfold worker_work;lia.
Qed.
Theorem equality_substitution_envelope n(t:Term nat(S n)) e M :
  nodes t<=M -> equality_mass e<=M -> equality_mass(equal_substitution t e)<=M ->
  snd(equal_substitution_run t e)<=worker_work M.
Proof.
  intros HT HE HM.
  assert(HEnv:equality_environment (fin_match(e,1)(fun i=>(Refl(var i),2))) (M+2) 2).
  { intro i;dependent elimination i;cbn [fin_match fst snd equality_mass nodes];split;lia. }
  pose proof(equal_replacements_work (S n) t n _ (M+2) 2 M ltac:(lia) HEnv
    ltac:(change(equality_mass(fst(equal_substitution_run t e))<=M);rewrite equal_substitution_value;exact HM))as H.
  change(snd(equal_substitution_run t e)<=
    (2+nodes t*equality_lift_charge(M+2)+32*(M+1)^5+4)*nodes t)in H.
  assert(HPoly:(2+nodes t*equality_lift_charge(M+2)+32*(M+1)^5+4)*nodes t<=
    128*(worker_base M)^6).
  { unfold equality_lift_charge,worker_base;cbn [Nat.pow];nia. }
  eapply Nat.le_trans;[exact H|eapply Nat.le_trans;[exact HPoly|apply polynomial_absorb;lia]].
Qed.

End CertificateWorkEnvelope.
Print Assumptions CertificateWorkEnvelope.substitution_envelope_data.
Print Assumptions CertificateWorkEnvelope.binder_envelope.
Print Assumptions CertificateWorkEnvelope.equality_substitution_envelope.
