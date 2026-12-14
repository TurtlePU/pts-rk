(** Direct substitution on typing skeletons. Old conversion interiors are
    never traversed. Agreement is proved with the actual original certificate
    substitution; placeholders are auxiliary and need subsequent filling. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateMass CertificateStructureMass CertificateTypingSkeleton.

Module CertificateSkeletonSubstitution.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass CertificateTypingSkeleton.CertificateTypingSkeleton.

Fixpoint replace {n} (p : Certificate n) {m}
  (s : Fin n -> Term nat m) (qs : Fin n -> Certificate m) : Certificate m :=
  match p in Certificate k return
    (Fin k -> Term nat m) -> (Fin k -> Certificate m) -> Certificate m with
  | SortRule a => fun s qs => SortRule a
  | VariableRule i A => fun s qs => qs i
  | ProductRule A B a b p q => fun s qs =>
      ProductRule (Syntax.replace s A) (Syntax.replace (transpose s) B) a b
        (replace p s qs) (replace q (transpose s) (lift_certificates s qs A))
  | AbstractionRule A t B a p q => fun s qs =>
      AbstractionRule (Syntax.replace s A) (Syntax.replace (transpose s) t)
        (Syntax.replace (transpose s) B) a
        (replace p s qs) (replace q (transpose s) (lift_certificates s qs A))
  | ApplicationRule t u A B p q => fun s qs =>
      ApplicationRule (Syntax.replace s t) (Syntax.replace s u)
        (Syntax.replace s A) (Syntax.replace (transpose s) B) (replace p s qs) (replace q s qs)
  | ConversionRule t A B a p q _ => fun s qs =>
      ConversionRule (Syntax.replace s t) (Syntax.replace s A) (Syntax.replace s B) a
        (replace p s qs) (replace q s qs) (Refl (Syntax.replace s A))
  end s qs.

Lemma lifted_strip n m (s : Fin n -> Term nat m) qs qs' A :
  (forall i,qs' i=strip (qs i)) -> forall i,
  lift_certificates s qs' A i=strip (lift_certificates s qs A i).
Proof.
  intros E i; dependent elimination i as [fzero|fsucc i];
    cbn [lift_certificates fin_match strip]; [reflexivity|].
  rewrite strip_rename,E; reflexivity.
Qed.

Theorem replace_agreement n (p : Certificate n) : forall m s qs qs',
  (forall i,qs' i=strip (qs i)) ->
  @replace n p m s qs'=strip (replace_certificate p s qs).
Proof.
  induction p; intros m s qs qs' E; cbn [replace replace_certificate strip];
    try reflexivity; try apply E.
  all: rewrite (IHp1 _ _ _ _ E).
  all: first [rewrite (IHp2 _ _ _ _ (lifted_strip _ _ _ _ _ _ E)) |
    rewrite (IHp2 _ _ _ _ E)]; reflexivity.
Qed.

Theorem replace_ignores_equalities n (p : Certificate n) : forall m s qs,
  @replace n (strip p) m s qs=replace p s qs.
Proof. induction p; intros; cbn [replace strip]; rewrite ?IHp1,?IHp2; reflexivity. Qed.

Lemma structure_extensional n (p : Certificate n) : forall m s qs qs',
  (forall i,structure_mass (qs i)=structure_mass (qs' i)) ->
  structure_mass (@replace_certificate n p m s qs)=structure_mass (replace_certificate p s qs').
Proof.
  induction p; intros m s qs qs' E; cbn [replace_certificate structure_mass];
    try reflexivity; try apply E.
  all: rewrite (IHp1 _ _ _ _ E).
  all: f_equal; apply IHp2; try exact E.
  all: intro i; dependent elimination i as [fzero|fsucc i];
    cbn [lift_certificates fin_match]; [reflexivity|rewrite !structure_rename; apply E].
Qed.

Theorem replace_structure n (p : Certificate n) : forall m s qs,
  structure_mass (@replace n p m s qs)=structure_mass (replace_certificate p s qs).
Proof.
  induction p; intros; cbn [replace replace_certificate structure_mass];
    rewrite ?IHp1,?IHp2; reflexivity.
Qed.

Theorem replace_bound n (p : Certificate n) m s qs K Q :
  1<=K -> (forall i,nodes (s i)<=K) -> (forall i,structure_mass (qs i)<=Q) ->
  structure_mass (@replace n p m s qs)<=structure_mass p*(Q+2+K*structure_mass p).
Proof. intros; rewrite replace_structure; apply structure_replace; assumption. Qed.

End CertificateSkeletonSubstitution.
Print Assumptions CertificateSkeletonSubstitution.replace_agreement.
Print Assumptions CertificateSkeletonSubstitution.replace_ignores_equalities.
Print Assumptions CertificateSkeletonSubstitution.replace_bound.
