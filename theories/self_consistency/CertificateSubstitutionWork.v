(** Work bound for the executable certificate substitution, including the
    callbacks accumulated under binders. The reserve tracks their increasing
    sizes and costs; it is not an output-size surrogate for execution. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateTraversalCost CertificateSubstitutionCost.

Module CertificateSubstitutionWork.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateTraversalCost.CertificateTraversalCost
  CertificateSubstitutionCost.CertificateSubstitutionCost.

Definition lift_budget P K V F := 2+P*F+(K*P)*(1+K*P)+8*(1+V)*V.

Lemma replace_term_nodes n (A:Term nat n) m sigma K C :
  1<=K -> term_environment sigma K C ->
  nodes(fst(@replaceCosted n A m sigma))<=K*nodes A.
Proof.
  intros HK HS;rewrite replaceCosted_correct.
  rewrite Nat.mul_comm;apply nodes_replace;[exact HK|intro i;exact(proj1(HS i))].
Qed.

Theorem lift_certificates_bounds n m sigma qs A K C M Q P V F :
  1<=K -> 1<=C -> term_environment sigma K C -> certificate_environment qs M Q ->
  nodes A<=P -> M<=V -> C+nodes A*liftCharge K<=F ->
  certificate_environment (@lift_certificates_run n m sigma qs A)
    (M+K*nodes A+1) (Q+lift_budget P K V F).
Proof.
  intros HK HC HS HQ HP HV HF i;dependent elimination i as [fzero|fsucc j].
  - change (certificate_mass (VariableRule fzero (fst(shiftCosted(fst(replaceCosted A sigma)))) )<=M+K*nodes A+1 /\
      1+snd(replaceCosted A sigma)+snd(shiftCosted(fst(replaceCosted A sigma)))<=Q+lift_budget P K V F).
    pose proof (replace_term_nodes _ A _ sigma K C HK HS) as HN.
    pose proof (term_replace_work _ A _ sigma K C F HK HC HS HF) as HT.
    pose proof (renameCosted_bound (fst(replaceCosted A sigma)) _
      (fun k=>(fsucc k,1)) 1 (fun _=>Nat.le_refl 1)) as HW.
    change (snd(shiftCosted(fst(replaceCosted A sigma)))<=
      nodes(fst(replaceCosted A sigma))*(1+nodes(fst(replaceCosted A sigma)))) in HW.
    split.
    + cbn [certificate_mass];rewrite shiftCosted_correct;unfold shift;rewrite nodes_rename;lia.
    + assert (HN' : nodes(fst(replaceCosted A sigma))<=K*P) by nia.
      assert (HW' : snd(shiftCosted(fst(replaceCosted A sigma)))<=(K*P)*(1+K*P)).
      { eapply Nat.le_trans;[exact HW|apply Nat.mul_le_mono;lia]. }
      assert (HT' : snd(replaceCosted A sigma)<=P*F) by nia.
      unfold lift_budget;lia.
  - change (certificate_mass(fst(rename_certificate_run (fst(qs j)) (fun k=>(fsucc k,1))))<=M+K*nodes A+1 /\
      1+snd(qs j)+snd(rename_certificate_run (fst(qs j)) (fun k=>(fsucc k,1)))<=Q+lift_budget P K V F).
    destruct(HQ j)as[HM HW].
    split.
    + rewrite (rename_certificate_value m (fst(qs j)) (S m) (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)),
        certificate_rename_mass;lia.
    + pose proof (rename_certificate_work m (fst(qs j)) (S m)
        (fun k=>(fsucc k,1)) 1 (1+V) (fun _=>Nat.le_refl 1) ltac:(lia)) as HR.
      assert (HR' : snd(rename_certificate_run (fst(qs j)) (fun k=>(fsucc k,1)))<=8*(1+V)*V).
      { eapply Nat.le_trans;[exact HR|apply Nat.mul_le_mono_l;lia]. }
      unfold lift_budget;lia.
Qed.

Theorem replace_certificate_reserve n (p:Certificate n) :
  forall m sigma qs K C M Q P V F B,
  1<=K -> 1<=C -> term_environment sigma K C -> certificate_environment qs M Q ->
  certificate_mass p<=P -> M+(K+1)*certificate_mass p<=V ->
  C+certificate_mass p*liftCharge K<=F ->
  Q+certificate_mass p*lift_budget P K V F<=B ->
  snd(@replace_certificate_run n p m sigma qs)<=8*(B+F+1)*certificate_mass p.
Proof.
  induction p;intros m sigma qs K C M Q P V F B HK HC HS HQ HP HV HF HB;
    cbn [certificate_mass] in HP,HV,HF,HB|-*.
  all: try specialize (IHp1 m sigma qs K C M Q P V F B HK HC HS HQ
    ltac:(lia) ltac:(nia) ltac:(nia) ltac:(nia)).
  all: try specialize (IHp2 m sigma qs K C M Q P V F B HK HC HS HQ
    ltac:(lia) ltac:(nia) ltac:(nia) ltac:(nia)).
  all: try specialize (IHp2 (S m) (liftSubst sigma) (lift_certificates_run sigma qs t)
    K (C+liftCharge K) (M+K*nodes t+1) (Q+lift_budget P K V F) P V F B HK ltac:(lia)
    (liftSubst_bounds sigma K C HK HC HS)
    (lift_certificates_bounds _ _ sigma qs t K C M Q P V F HK HC HS HQ
      ltac:(lia) ltac:(nia) ltac:(nia))
    ltac:(lia) ltac:(nia) ltac:(nia) ltac:(nia)).
  all: cbn [replace_certificate_run build2 build4 build5 build6 snd].
  all: substitution_term_work sigma K C F HK HC HS.
  all: try match goal with H : certificate_environment ?r _ _ |- context [snd(?r ?i)] =>
    pose proof(H i)as[HM HW] end.
  all: try pose proof (replace_equality_work _ e m sigma K C F HK HC HS ltac:(nia)) as HE.
  all: assert (HQB : Q<=B) by lia;assert (HFP : 1<=F) by lia.
  all: clear HP HV HF HB HK HC HS HQ.
  all: nia.
Qed.

Definition substitution_work P K C M Q :=
  let V:=M+(K+1)*P in let F:=C+P*liftCharge K in
  8*(Q+P*lift_budget P K V F+F+1)*P.

Theorem replace_certificate_work n (p:Certificate n) m sigma qs K C M Q :
  1<=K -> 1<=C -> term_environment sigma K C -> certificate_environment qs M Q ->
  snd(@replace_certificate_run n p m sigma qs)<=substitution_work (certificate_mass p) K C M Q.
Proof.
  intros HK HC HS HQ;unfold substitution_work.
  eapply replace_certificate_reserve with (K:=K)(C:=C)(M:=M)(Q:=Q)
    (P:=certificate_mass p)(V:=M+(K+1)*certificate_mass p);
    try assumption;reflexivity.
Qed.

End CertificateSubstitutionWork.
Print Assumptions CertificateSubstitutionWork.lift_certificates_bounds.
Print Assumptions CertificateSubstitutionWork.replace_certificate_work.
