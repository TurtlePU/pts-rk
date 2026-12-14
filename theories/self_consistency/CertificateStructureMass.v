(** Typing-structure mass of ORIGINAL certificates. Every typing premise and
    raw term field is counted; equality-code interiors have a separate bound.
    This changes no certificate, checker, producer or source judgment. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateMass.

Module CertificateStructureMass.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass.

Fixpoint structure_mass {n} (p : Certificate n) : nat :=
  match p with
  | SortRule _ => 1
  | VariableRule _ A => S (nodes A)
  | ProductRule A B _ _ p q => 1 + nodes A + nodes B + structure_mass p + structure_mass q
  | AbstractionRule A t B _ p q => 1 + nodes A + nodes t + nodes B + structure_mass p + structure_mass q
  | ApplicationRule t u A B p q => 1 + nodes t + nodes u + nodes A + nodes B + structure_mass p + structure_mass q
  | ConversionRule t A B _ p q e => 1 + nodes t + nodes A + nodes B + structure_mass p + structure_mass q
  end.

Lemma positive n (p : Certificate n) : 1 <= structure_mass p.
Proof. destruct p; cbn [structure_mass]; lia. Qed.
Lemma full_mass n (p : Certificate n) : structure_mass p <= certificate_mass p.
Proof. induction p; cbn [structure_mass certificate_mass]; lia. Qed.

Fixpoint equality_bound {n} (p : Certificate n) E : Prop :=
  match p with
  | SortRule _ | VariableRule _ _ => True
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q => equality_bound p E /\ equality_bound q E
  | ConversionRule _ _ _ _ p q e =>
      equality_bound p E /\ equality_bound q E /\ equality_mass e <= E
  end.
Lemma total_mass n (p : Certificate n) E :
  equality_bound p E -> certificate_mass p <= structure_mass p * (E+1).
Proof.
  induction p; cbn [equality_bound certificate_mass structure_mass]; intros H;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with IH : ?P -> _ , H : ?P |- _ => specialize (IH H) end; nia.
Qed.

Lemma structure_rename n (p : Certificate n) : forall m f,
  structure_mass (@rename_certificate n p m f) = structure_mass p.
Proof. induction p; intros; cbn [rename_certificate structure_mass]; rewrite ?nodes_rename, ?IHp1, ?IHp2; reflexivity. Qed.

Lemma lift_structure n m s (qs : Fin n -> Certificate m) A K Q :
  1 <= K -> (forall i, nodes (s i) <= K) ->
  (forall i, structure_mass (qs i) <= Q) ->
  forall i, structure_mass (lift_certificates s qs A i) <= Q + 1 + nodes A * K.
Proof.
  intros HK HS HQ i; dependent elimination i as [fzero | fsucc j].
  - change (S (nodes (shift (replace s A))) <= Q + 1 + nodes A * K).
    unfold shift; rewrite nodes_rename; pose proof (nodes_replace A m s K HK HS); lia.
  - change (structure_mass (rename_certificate (qs j) fsucc) <= Q + 1 + nodes A * K).
    rewrite structure_rename; specialize (HQ j); lia.
Qed.

(** A single global coefficient absorbs the certificates introduced at each
    binder. [P] is the original tree size, not the size of an expanded result. *)
Lemma structure_replace n (p : Certificate n) : forall m s qs K Q,
  1 <= K -> (forall i, nodes (s i) <= K) ->
  (forall i, structure_mass (qs i) <= Q) ->
  structure_mass (@replace_certificate n p m s qs) <=
    structure_mass p * (Q + 2 + K * structure_mass p).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros m s qs K Q HK HS HQ.
  1: solve [cbn [replace_certificate structure_mass]; nia].
  1: solve [cbn [replace_certificate structure_mass]; specialize (HQ i); nia].
  all: assert (HT : forall i, nodes (transpose s i) <= K)
    by (apply transpose_nodes; assumption).
  all: pose proof (nodes_replace A m s K HK HS) as HA.
  all: try pose proof (nodes_replace B (S m) (transpose s) K HK HT) as HB.
  all: try pose proof (nodes_replace B m s K HK HS) as HB.
  all: try pose proof (nodes_replace t (S m) (transpose s) K HK HT) as Ht.
  all: try pose proof (nodes_replace t m s K HK HS) as Ht.
  all: try pose proof (nodes_replace u m s K HK HS) as Hu.
  all: specialize (IHp m s qs K Q HK HS HQ).
  all: try (pose proof (lift_structure _ _ s qs A K Q HK HS HQ) as HL;
    specialize (IHq (S m) (transpose s) (lift_certificates s qs A) K
      (Q + 1 + nodes A * K) HK HT HL)).
  all: try specialize (IHq m s qs K Q HK HS HQ).
  all: cbn [replace_certificate structure_mass] in *; nia.
Qed.

End CertificateStructureMass.
Print Assumptions CertificateStructureMass.structure_replace.
Print Assumptions CertificateStructureMass.total_mass.
