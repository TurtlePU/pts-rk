(** Transport depends only on typing fields. It can consume its own stripped
    outputs directly; no old equality witnesses need to be restored between
    successive instructions. *)
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateTypingSkeleton
  CertificateSkeletonViews CertificateSkeletonTransport CertificateParallelTraces.

Module CertificateSkeletonEquivalence.
Import NativeProofCodes.NativeProofCodes CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateSkeletonViews.CertificateSkeletonViews CertificateSkeletonTransport.CertificateSkeletonTransport
  CertificateParallelTraces.CertificateParallelTraces.

Lemma stored_strip n (p : Certificate n) : stored (strip p)=
  match stored p with Some (r,q)=>Some (r,strip q)|None=>None end.
Proof. destruct p; reflexivity. Qed.
Lemma product_fields_strip n (p : Certificate n) : product_fields (strip p)=
  match product_fields p with Some (a,(b,(p,q)))=>Some (a,(b,(strip p,strip q)))|None=>None end.
Proof. unfold product_fields; rewrite head_strip; destruct (head p); reflexivity. Qed.
Lemma lambda_fields_strip n (p : Certificate n) : lambda_fields (strip p)=
  match lambda_fields p with Some (a,(B,(p,q)))=>Some (a,(B,(strip p,strip q)))|None=>None end.
Proof. unfold lambda_fields; rewrite head_strip; destruct (head p); reflexivity. Qed.
Lemma application_fields_strip n (p : Certificate n) : application_fields (strip p)=
  match application_fields p with Some (A,(B,(p,q)))=>Some (A,(B,(strip p,strip q)))|None=>None end.
Proof. unfold application_fields; rewrite head_strip; destruct (head p); reflexivity. Qed.

Theorem visit_strip n (s : instruction n) : forall G p,
  visit s G (strip p)=visit s G p.
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G p; cbn [visit].
  - rewrite strip_idempotent; reflexivity.
  - rewrite stored_strip,product_fields_strip,strip_type.
    destruct (stored p) as [[r pc]|],(product_fields p) as [[i [j [pa pb]]]|];
      cbn; try reflexivity.
    rewrite IHa,IHb,!strip_idempotent; reflexivity.
  - rewrite stored_strip,lambda_fields_strip,strip_type.
    destruct (stored p) as [[r pc]|],(lambda_fields p) as [[i [C [pa pb]]]|];
      cbn; try reflexivity.
    rewrite IHa,IHb,!strip_idempotent; reflexivity.
  - rewrite stored_strip,application_fields_strip,strip_type.
    destruct (stored p) as [[r pc]|],(application_fields p) as [[A [B [pf pu]]]|];
      cbn; try reflexivity.
    rewrite IHf,IHu,!strip_idempotent; reflexivity.
  - rewrite stored_strip,application_fields_strip,strip_type.
    destruct (stored p) as [[r pc]|],(application_fields p) as [[A [B [pf pu]]]|];
      cbn; try reflexivity.
    rewrite lambda_fields_strip; destruct (lambda_fields pf) as [[i [C [pa pb]]]|];
      cbn; try reflexivity.
    rewrite IHb,IHu,!strip_idempotent; reflexivity.
Qed.

Corollary visit_shape n (s : instruction n) G p q : strip p=strip q -> visit s G p=visit s G q.
Proof. intro E; rewrite <-(visit_strip _ s G p),<-(visit_strip _ s G q),E; reflexivity. Qed.

End CertificateSkeletonEquivalence.
Print Assumptions CertificateSkeletonEquivalence.visit_strip.
Print Assumptions CertificateSkeletonEquivalence.visit_shape.
