(** Both endpoints are computed together. Beta targets use the existing
    costed annotated substitution; congruence callbacks can reuse the result. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificateTraversalCost.

Module CertificateEndpointCost.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateTraversalCost.CertificateTraversalCost.

Definition endpoints_map {A B} (f:A->B) (x:A*nat) := (f(fst x),3+snd x).
Fixpoint step_endpoints_run {n} (p:StepCode n) : (Term nat n*Term nat n)*nat :=
  match p with
  | Contract A t u => let r:=substCosted t u in ((app(lam A t)u,fst r),3+snd r)
  | PiLeft p B => endpoints_map (fun r=>(Π(fst r)B,Π(snd r)B)) (step_endpoints_run p)
  | PiRight A p => endpoints_map (fun r=>(Π A(fst r),Π A(snd r))) (step_endpoints_run p)
  | LamLeft p t => endpoints_map (fun r=>(lam(fst r)t,lam(snd r)t)) (step_endpoints_run p)
  | LamRight A p => endpoints_map (fun r=>(lam A(fst r),lam A(snd r))) (step_endpoints_run p)
  | AppLeft p u => endpoints_map (fun r=>(app(fst r)u,app(snd r)u)) (step_endpoints_run p)
  | AppRight t p => endpoints_map (fun r=>(app t(fst r),app t(snd r))) (step_endpoints_run p)
  end.
Fixpoint equality_endpoints_run {n} (e:EqualityCode n) : (Term nat n*Term nat n)*nat :=
  match e with
  | Refl t => ((t,t),1)
  | Reduce p => build1 (fun r=>r) (step_endpoints_run p)
  | Symmetry e => build1 (fun r=>(snd r,fst r)) (equality_endpoints_run e)
  | Transitivity e f => build2 (fun r s=>(fst r,snd s)) (equality_endpoints_run e) (equality_endpoints_run f)
  end.

Theorem step_endpoints_value n (p:StepCode n) :
  fst(step_endpoints_run p)=(step_source p,step_target p).
Proof.
  induction p;cbn [step_endpoints_run step_source step_target endpoints_map fst snd];
    rewrite ?IHp,?substCosted_correct;reflexivity.
Qed.
Theorem equality_endpoints_value n (p:EqualityCode n) :
  fst(equality_endpoints_run p)=(equality_source p,equality_target p).
Proof.
  induction p;cbn [equality_endpoints_run equality_source equality_target build1 build2 fst snd];
    rewrite ?IHp,?IHp1,?IHp2,?step_endpoints_value;reflexivity.
Qed.

Lemma subst_work_envelope n (t:Term nat(S n)) u M : nodes t<=M -> nodes u<=M ->
  snd(substCosted t u)<=4*(M+1)^4.
Proof.
  intros HT HU;pose proof (substCosted_bound t u)as H.
  assert (HL : liftCharge(nodes u)<=2*(M+1)^2) by (unfold liftCharge;cbn [Nat.pow];nia).
  assert (HB : nodes t*(1+nodes t*liftCharge(nodes u))<=M*(1+M*(2*(M+1)^2))).
  { apply Nat.mul_le_mono;[exact HT|apply Nat.add_le_mono_l,Nat.mul_le_mono;assumption]. }
  eapply Nat.le_trans;[exact H|];eapply Nat.le_trans;[exact HB|cbn [Nat.pow];nia].
Qed.
Theorem step_endpoints_work n (p:StepCode n) : forall M,step_mass p<=M ->
  snd(step_endpoints_run p)<=8*(M+1)^4*step_mass p.
Proof.
  induction p;intros M HM;cbn [step_mass] in HM|-*.
  all: assert (HP : 1<=(M+1)^4) by
    (change (1^4<=(M+1)^4);apply Nat.pow_le_mono_l;lia).
  all: try specialize (IHp M ltac:(lia)).
  all: cbn [step_endpoints_run endpoints_map snd];try nia.
  pose proof (subst_work_envelope _ t0 t1 M ltac:(lia) ltac:(lia)) as HS.
  nia.
Qed.
Theorem equality_endpoints_work n (p:EqualityCode n) : forall M,equality_mass p<=M ->
  snd(equality_endpoints_run p)<=8*(M+1)^4*equality_mass p.
Proof.
  induction p as [t|p|p IHp|p IHp q IHq];intros M HM;cbn [equality_mass] in HM|-*.
  all: assert (HP : 1<=(M+1)^4) by
    (change (1^4<=(M+1)^4);apply Nat.pow_le_mono_l;lia).
  all: try specialize (IHp M ltac:(lia)).
  all: try specialize (IHq M ltac:(lia)).
  all: cbn [equality_endpoints_run build1 build2 snd];try nia.
  pose proof (step_endpoints_work _ p M ltac:(lia));nia.
Qed.

End CertificateEndpointCost.
Print Assumptions CertificateEndpointCost.equality_endpoints_value.
Print Assumptions CertificateEndpointCost.equality_endpoints_work.
