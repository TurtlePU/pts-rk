(** Replacing only equality trees in original six-rule certificates. All
    typing constructors, annotations, grades, premises and producer behavior
    are preserved. The new equality trees are checked against their endpoints. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateEqualityOperations CertificateStructureMass CertificateClassifierBounds
  CertificateHereditaryCache PositiveNormalizationSourceCoverage.

Module CertificateRewitnessing.
Import NativeProofCodes.NativeProofCodes CertificateEqualityOperations.CertificateEqualityOperations
  CertificateStructureMass.CertificateStructureMass CertificateClassifierBounds.CertificateClassifierBounds
  CertificateHereditaryCache.CertificateHereditaryCache.

Inductive same_typing : forall n,Certificate n->Certificate n->Prop :=
| same_sort n a : same_typing n (SortRule a) (SortRule a)
| same_variable n i A : same_typing n (VariableRule i A) (VariableRule i A)
| same_product n A B a b p q p' q' :
    same_typing n p p' -> same_typing (S n) q q' ->
    same_typing n (ProductRule A B a b p q) (ProductRule A B a b p' q')
| same_lambda n A t B a p q p' q' :
    same_typing n p p' -> same_typing (S n) q q' ->
    same_typing n (AbstractionRule A t B a p q) (AbstractionRule A t B a p' q')
| same_application n t u A B p q p' q' :
    same_typing n p p' -> same_typing n q q' ->
    same_typing n (ApplicationRule t u A B p q) (ApplicationRule t u A B p' q')
| same_conversion n t A B a p q p' q' e f :
    same_typing n p p' -> same_typing n q q' -> witnessed f A B ->
    same_typing n (ConversionRule t A B a p q e) (ConversionRule t A B a p' q' f).

Theorem fields n p q : same_typing n p q -> subject q=subject p /\ type q=type p.
Proof. intro H; destruct H; split; reflexivity. Qed.
Theorem structure n p q : same_typing n p q -> structure_mass q=structure_mass p.
Proof. intro H; induction H; cbn [structure_mass]; lia. Qed.
Theorem depth n p q : same_typing n p q -> height q=height p.
Proof. intro H; induction H; cbn [height]; congruence. Qed.
Lemma matches_same n p q : same_typing n p q -> forall t A,matchesb q t A=matchesb p t A.
Proof. intros H t A; destruct (fields _ _ _ H) as [HS HT]; unfold matchesb; now rewrite HS,HT. Qed.

Theorem checker n p q : same_typing n p q -> forall G,check G p=true -> check G q=true.
Proof.
  intro H; induction H; intros G HP; cbn [check] in HP |- *; try exact HP.
  all: repeat match goal with H : same_typing _ _ ?q |- context [matchesb ?q ?t ?A] =>
    rewrite (matches_same _ _ _ H t A) end.
  all: repeat rewrite andb_true_iff in HP |- *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat match goal with H : witnessed _ _ _ |- _ => destruct H as [? [? ?]] end.
  all: repeat split; try assumption; try (apply IHsame_typing1; assumption);
    try (apply IHsame_typing2; assumption).
  all: apply term_eqb_correct; assumption.
Qed.

Theorem cache n p q : same_typing n p q ->
  (core p<->core q) /\ (cached p<->cached q).
Proof. intro H; induction H; cbn [core cached]; tauto. Qed.

Theorem producer n p q : same_typing n p q -> forall G,
  PositiveNormalizationSourceCoverage.produce G q=PositiveNormalizationSourceCoverage.produce G p.
Proof.
  intro H; induction H; intro G; cbn [PositiveNormalizationSourceCoverage.produce];
    rewrite ?IHsame_typing1,?IHsame_typing2; reflexivity.
Qed.
End CertificateRewitnessing.
Print Assumptions CertificateRewitnessing.checker.
Print Assumptions CertificateRewitnessing.cache.
Print Assumptions CertificateRewitnessing.producer.
