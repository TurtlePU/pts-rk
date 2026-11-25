(** Auxiliary typing skeletons retain every original typing field and replace
    conversion witnesses by placeholders. They are NOT claimed to pass the
    original checker. The executable equality recoder fills these holes and
    has exactly the same result and work on a certificate and its skeleton. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateMass CertificateRankBounds CertificateStructureMass
  CertificateRewitnessing CertificateEqualityExecution PositiveNormalizationSourceCoverage.

Module CertificateTypingSkeleton.
Import RankEstimate NativeProofCodes.NativeProofCodes
  CertificateRenaming.CertificateRenaming CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds CertificateStructureMass.CertificateStructureMass.

Fixpoint strip {n} (p : Certificate n) : Certificate n :=
  match p with
  | SortRule a => SortRule a
  | VariableRule i A => VariableRule i A
  | ProductRule A B a b p q => ProductRule A B a b (strip p) (strip q)
  | AbstractionRule A t B a p q => AbstractionRule A t B a (strip p) (strip q)
  | ApplicationRule t u A B p q => ApplicationRule t u A B (strip p) (strip q)
  | ConversionRule t A B a p q _ => ConversionRule t A B a (strip p) (strip q) (Refl A)
  end.

Lemma strip_idempotent n (p : Certificate n) : strip (strip p)=strip p.
Proof. induction p; cbn [strip]; congruence. Qed.
Lemma strip_subject n (p : Certificate n) : subject (strip p)=subject p.
Proof. destruct p; reflexivity. Qed.
Lemma strip_type n (p : Certificate n) : type (strip p)=type p.
Proof. destruct p; reflexivity. Qed.
Lemma strip_structure n (p : Certificate n) : structure_mass (strip p)=structure_mass p.
Proof. induction p; cbn [strip structure_mass]; lia. Qed.
Lemma strip_mass n (p : Certificate n) : certificate_mass (strip p)<=2*structure_mass p.
Proof. induction p; cbn [strip certificate_mass equality_mass structure_mass]; lia. Qed.
Lemma strip_rank n (p : Certificate n) : certificate_rank (strip p)<=certificate_rank p.
Proof.
  induction p; cbn [strip certificate_rank equality_rank maximum List.fold_right]; lia.
Qed.
Lemma strip_rename n (p : Certificate n) : forall m rho,
  strip (@rename_certificate n p m rho)=rename_certificate (strip p) rho.
Proof. induction p; intros; cbn [strip rename_certificate rename_equality]; congruence. Qed.

Lemma strip_same_typing n p q : CertificateRewitnessing.same_typing n p q -> strip p=strip q.
Proof. intro H; induction H; cbn [strip]; congruence. Qed.
Lemma strip_producer n (p : Certificate n) G :
  PositiveNormalizationSourceCoverage.produce G (strip p)=PositiveNormalizationSourceCoverage.produce G p.
Proof.
  revert G; induction p; intro G; cbn [strip PositiveNormalizationSourceCoverage.produce];
    rewrite ?IHp1,?IHp2; reflexivity.
Qed.

Theorem strip_execution n (p : Certificate n) fuel :
  CertificateEqualityExecution.run fuel (strip p)=CertificateEqualityExecution.run fuel p.
Proof. induction p; cbn [strip CertificateEqualityExecution.run]; congruence. Qed.
Theorem strip_requirements n (p : Certificate n) H K R :
  CertificateEqualityExecution.requirements (strip p) H K R <->
  CertificateEqualityExecution.requirements p H K R.
Proof. induction p; cbn [strip CertificateEqualityExecution.requirements]; tauto. Qed.

Theorem shape_execution n (p q : Certificate n) fuel : strip p=strip q ->
  CertificateEqualityExecution.run fuel p=CertificateEqualityExecution.run fuel q.
Proof. intro E; rewrite <-(strip_execution n p fuel),<-(strip_execution n q fuel),E; reflexivity. Qed.

Theorem filled_shape_checked n (p q : Certificate n) fuel out G :
  strip p=strip q -> check G p=true ->
  fst (CertificateEqualityExecution.run fuel q)=Some out ->
  CertificateRewitnessing.same_typing n p out /\ check G out=true /\
    PositiveNormalizationSourceCoverage.produce G out=PositiveNormalizationSourceCoverage.produce G p.
Proof.
  intros E HP Hout; rewrite <-(shape_execution _ _ _ fuel E) in Hout.
  pose proof (CertificateEqualityExecution.run_sound _ _ _ _ Hout) as H.
  split; [exact H|split].
  - exact (CertificateRewitnessing.checker _ _ _ H G HP).
  - exact (CertificateRewitnessing.producer _ _ _ H G).
Qed.

End CertificateTypingSkeleton.
Print Assumptions CertificateTypingSkeleton.strip_mass.
Print Assumptions CertificateTypingSkeleton.strip_rename.
Print Assumptions CertificateTypingSkeleton.strip_execution.
Print Assumptions CertificateTypingSkeleton.filled_shape_checked.
