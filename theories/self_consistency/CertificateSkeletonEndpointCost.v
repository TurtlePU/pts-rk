(** Costed instruction endpoints and certificate views. Substitutions hidden
    in beta targets and application types use the existing annotated worker.
    The bounds hold for raw inputs, independently of typing or normalization. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateStructureMass CertificateSkeletonViews CertificateParallelTraces
  CertificateConversionBounds CertificateTraversalCost.

Module CertificateSkeletonEndpointCost.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass CertificateSkeletonViews.CertificateSkeletonViews
  CertificateParallelTraces.CertificateParallelTraces CertificateConversionBounds.CertificateConversionBounds
  CertificateTraversalCost.CertificateTraversalCost.

Definition subst_charge M := M*(1+M*(M*(1+M)+1)).
Lemma subst_work n (b : Term nat (S n)) (u : Term nat n) M :
  nodes b<=M -> nodes u<=M -> snd (substCosted b u)<=subst_charge M.
Proof.
  intros HB HU; eapply Nat.le_trans; [apply substCosted_bound|].
  unfold liftCharge,subst_charge; apply Nat.mul_le_mono; [exact HB|].
  apply Nat.add_le_mono_l,Nat.mul_le_mono; [exact HB|].
  apply Nat.add_le_mono_r,Nat.mul_le_mono; lia.
Qed.
Lemma subst_charge_mono M N : M<=N -> subst_charge M<=subst_charge N.
Proof.
  intro H; unfold subst_charge; apply Nat.mul_le_mono; [exact H|].
  apply Nat.add_le_mono_l,Nat.mul_le_mono; [exact H|].
  apply Nat.add_le_mono_r,Nat.mul_le_mono; lia.
Qed.

Fixpoint endpoints {n} (s : instruction n) : (Term nat n * Term nat n)*nat :=
  match s with
  | Stay t=>((t,t),1)
  | Product a b=>let ar:=endpoints a in let br:=endpoints b in
      ((Π (fst (fst ar)) (fst (fst br)),Π (snd (fst ar)) (snd (fst br))),3+snd ar+snd br)
  | Lambda a b=>let ar:=endpoints a in let br:=endpoints b in
      ((lam (fst (fst ar)) (fst (fst br)),lam (snd (fst ar)) (snd (fst br))),3+snd ar+snd br)
  | Application a b=>let ar:=endpoints a in let br:=endpoints b in
      ((app (fst (fst ar)) (fst (fst br)),app (snd (fst ar)) (snd (fst br))),3+snd ar+snd br)
  | Beta A b u=>let br:=endpoints b in let ur:=endpoints u in
      let tr:=substCosted (snd (fst br)) (snd (fst ur)) in
      ((app (lam A (fst (fst br))) (fst (fst ur)),fst tr),4+snd br+snd ur+snd tr)
  end.

Theorem endpoints_value n (s : instruction n) : fst (endpoints s)=(source s,target s).
Proof.
  induction s; cbn [endpoints source target fst]; rewrite ?IHs1,?IHs2; cbn [fst snd];
    try reflexivity; rewrite substCosted_correct; reflexivity.
Qed.

Lemma endpoint_size n (s : instruction n) K :
  nodes (source s)<=K -> nodes (target s)<=2^K.
Proof.
  intro H; eapply Nat.le_trans; [apply parallel_nodes,instruction_sound|].
  apply Nat.pow_le_mono_r; lia.
Qed.

Theorem endpoints_work n (s : instruction n) : forall K,
  nodes (source s)<=K -> snd (endpoints s)<=(4+subst_charge (2^K))*weight s.
Proof.
  induction s; intros K HK; cbn [source nodes] in HK;
    cbn [endpoints weight snd]; rewrite ?endpoints_value; cbn [fst snd].
  - nia.
  - specialize (IHs1 K ltac:(lia)); specialize (IHs2 K ltac:(lia)); nia.
  - specialize (IHs1 K ltac:(lia)); specialize (IHs2 K ltac:(lia)); nia.
  - specialize (IHs1 K ltac:(lia)); specialize (IHs2 K ltac:(lia)); nia.
  - specialize (IHs1 K ltac:(lia)); specialize (IHs2 K ltac:(lia)).
    pose proof (subst_work _ (target s1) (target s2) (2^K)
      (endpoint_size _ s1 K ltac:(lia)) (endpoint_size _ s2 K ltac:(lia))); nia.
Qed.

Definition type_run {n} (p : Certificate n) : Term nat n*nat :=
  match p in Certificate k return Term nat k*nat with
  | ApplicationRule _ u _ B _ _=>build1 (fun t=>t) (substCosted B u)
  | q=>(type q,1)
  end.
Lemma type_value n (p : Certificate n) : fst (type_run p)=type p.
Proof. destruct p; cbn [type_run type build1 fst]; try reflexivity; apply substCosted_correct. Qed.
Lemma type_work n (p : Certificate n) M :
  structure_mass p<=M -> snd (type_run p)<=1+subst_charge M.
Proof.
  destruct p; cbn [type_run type build1 snd structure_mass]; intro H; try lia.
  pose proof (subst_work _ t2 t0 M ltac:(lia) ltac:(lia)); lia.
Qed.
Lemma type_size n (p : Certificate n) : nodes (type p)<=structure_mass p^2.
Proof.
  destruct p; cbn [type structure_mass nodes]; try (cbn [Nat.pow]; nia).
  pose proof (nodes_subst t2 t0); cbn [Nat.pow]; nia.
Qed.

Fixpoint head_run {n} (p : Certificate n) : Certificate n*nat :=
  match p in Certificate k return Certificate k*nat with
  | ConversionRule _ _ _ _ p _ _=>build1 (fun p=>p) (head_run p)
  | q=>(q,1)
  end.
Lemma head_value n (p : Certificate n) : fst (head_run p)=head p.
Proof. induction p; cbn [head_run head build1 fst]; congruence. Qed.
Lemma head_work n (p : Certificate n) : snd (head_run p)<=structure_mass p.
Proof. induction p; cbn [head_run build1 snd structure_mass]; lia. Qed.
Lemma head_mass n (p : Certificate n) : structure_mass (head p)<=structure_mass p.
Proof. induction p; cbn [head structure_mass]; lia. Qed.
Lemma stored_mass n (p : Certificate n) a q : stored p=Some (a,q) -> structure_mass q<=structure_mass p.
Proof. destruct p; cbn [stored]; intro E; try discriminate; injection E as <- <-; cbn [structure_mass]; lia. Qed.

End CertificateSkeletonEndpointCost.
Print Assumptions CertificateSkeletonEndpointCost.endpoints_value.
Print Assumptions CertificateSkeletonEndpointCost.endpoints_work.
Print Assumptions CertificateSkeletonEndpointCost.type_work.
Print Assumptions CertificateSkeletonEndpointCost.head_work.
