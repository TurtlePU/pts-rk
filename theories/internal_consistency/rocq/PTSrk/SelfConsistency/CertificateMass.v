(** Structural sizes for the ACTUAL certificate transformations. Sort values
    and variable indices are charged separately by the encoding comparison;
    renaming therefore preserves these sizes exactly. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution.

Module CertificateMass.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution.

Fixpoint step_mass {n} (p : StepCode n) : nat :=
  match p with
  | Contract A t u => 1 + nodes A + nodes t + nodes u
  | PiLeft p B | LamLeft p B | AppLeft p B => 1 + step_mass p + nodes B
  | PiRight A p | LamRight A p | AppRight A p => 1 + nodes A + step_mass p
  end.
Fixpoint equality_mass {n} (e : EqualityCode n) : nat :=
  match e with
  | Refl t => S (nodes t)
  | Reduce p => S (step_mass p)
  | Symmetry e => S (equality_mass e)
  | Transitivity e f => S (equality_mass e + equality_mass f)
  end.
Fixpoint certificate_mass {n} (p : Certificate n) : nat :=
  match p with
  | SortRule _ => 1
  | VariableRule _ A => S (nodes A)
  | ProductRule A B _ _ p q => 1 + nodes A + nodes B + certificate_mass p + certificate_mass q
  | AbstractionRule A t B _ p q => 1 + nodes A + nodes t + nodes B + certificate_mass p + certificate_mass q
  | ApplicationRule t u A B p q => 1 + nodes t + nodes u + nodes A + nodes B + certificate_mass p + certificate_mass q
  | ConversionRule t A B _ p q e => 1 + nodes t + nodes A + nodes B + certificate_mass p + certificate_mass q + equality_mass e
  end.
Fixpoint context_mass {n} (G : Ctx nat n) : nat :=
  match G with ε => 0 | G & A => S (context_mass G + nodes A) end.

Lemma step_mass_positive n (p : StepCode n) : 1 <= step_mass p.
Proof. destruct p; cbn [step_mass]; lia. Qed.
Lemma equality_mass_positive n (e : EqualityCode n) : 1 <= equality_mass e.
Proof. destruct e; cbn [equality_mass]; lia. Qed.
Lemma certificate_mass_positive n (p : Certificate n) : 1 <= certificate_mass p.
Proof. destruct p; cbn [certificate_mass]; lia. Qed.

Lemma step_rename_mass n (p : StepCode n) : forall m f,
  step_mass (@rename_step n p m f) = step_mass p.
Proof. induction p; intros; cbn [rename_step step_mass]; rewrite ?nodes_rename, ?IHp; reflexivity. Qed.
Lemma equality_rename_mass n (e : EqualityCode n) : forall m f,
  equality_mass (@rename_equality n e m f) = equality_mass e.
Proof. induction e; intros; cbn [rename_equality equality_mass]; rewrite ?nodes_rename, ?step_rename_mass, ?IHe, ?IHe1, ?IHe2; reflexivity. Qed.
Lemma certificate_rename_mass n (p : Certificate n) : forall m f,
  certificate_mass (@rename_certificate n p m f) = certificate_mass p.
Proof. induction p; intros; cbn [rename_certificate certificate_mass]; rewrite ?nodes_rename, ?equality_rename_mass, ?IHp1, ?IHp2; reflexivity. Qed.

Lemma transpose_nodes n m (s : Fin n -> Term nat m) K :
  1 <= K -> (forall i, nodes (s i) <= K) ->
  forall i, nodes (transpose s i) <= K.
Proof.
  intros HK HS i; dependent elimination i; cbn [transpose fin_match nodes].
  - exact HK.
  - match goal with j : Fin _ |- _ =>
      change (nodes (rename fsucc (s j)) <= K) end.
    rewrite nodes_rename; apply HS.
Qed.

Lemma step_replace_mass n (p : StepCode n) : forall m s K,
  1 <= K -> (forall i, nodes (s i) <= K) ->
  step_mass (@replace_step n p m s) <= step_mass p * K.
Proof.
  induction p; intros m s K HK HS; cbn [replace_step step_mass].
  all: repeat match goal with
  | |- context [nodes (replace ?r ?t)] =>
      let x := fresh "x" in let E := fresh "E" in let H := fresh "H" in
      remember (nodes (replace r t)) as x eqn:E;
      assert (H : x <= nodes t * K) by
        (subst x; apply nodes_replace; auto using transpose_nodes)
  end.
  all: try specialize (IHp _ _ K HK HS).
  all: try specialize (IHp _ _ K HK (transpose_nodes _ _ _ _ HK HS)).
  all: nia.
Qed.

Lemma equality_replace_mass n (e : EqualityCode n) : forall m s K,
  1 <= K -> (forall i, nodes (s i) <= K) ->
  equality_mass (@replace_equality n e m s) <= equality_mass e * K.
Proof.
  induction e as [t|p|e IHe|e IHe1 f IHe2];
    intros m s K HK HS; cbn [replace_equality equality_mass].
  - pose proof (nodes_replace t m s K HK HS); nia.
  - pose proof (step_replace_mass _ p m s K HK HS); nia.
  - specialize (IHe m s K HK HS); nia.
  - specialize (IHe1 m s K HK HS); specialize (IHe2 m s K HK HS); nia.
Qed.

Lemma lookup_nodes n (G : Ctx nat n) i : nodes (G !! i) <= context_mass G.
Proof.
  revert i; induction G; intro i.
  - dependent elimination i.
  - dependent elimination i as [fzero | fsucc j].
    + change (nodes (shift t) <= S (context_mass G + nodes t)).
      unfold shift; rewrite nodes_rename; lia.
    + change (nodes (shift (G !! j)) <= S (context_mass G + nodes t)).
      unfold shift; rewrite nodes_rename; specialize (IHG j); lia.
Qed.

Lemma lift_certificates_mass n m s (qs : Fin n -> Certificate m) A K Q :
  1 <= K -> (forall i, nodes (s i) <= K) ->
  (forall i, certificate_mass (qs i) <= Q) ->
  forall i, certificate_mass (lift_certificates s qs A i) <= Q + 1 + nodes A * K.
Proof.
  intros HK HS HQ i; dependent elimination i as [fzero | fsucc j].
  - change (S (nodes (shift (replace s A))) <= Q + 1 + nodes A * K).
    unfold shift; rewrite nodes_rename; pose proof (nodes_replace A m s K HK HS); lia.
  - change (certificate_mass (rename_certificate (qs j) fsucc) <= Q + 1 + nodes A * K).
    rewrite certificate_rename_mass; specialize (HQ j); lia.
Qed.

(** A single global coefficient absorbs the certificates introduced at each
    binder. [P] is the original tree size, not the size of an expanded result. *)
Lemma certificate_replace_mass n (p : Certificate n) : forall m s qs K Q,
  1 <= K -> (forall i, nodes (s i) <= K) ->
  (forall i, certificate_mass (qs i) <= Q) ->
  certificate_mass (@replace_certificate n p m s qs) <=
    certificate_mass p * (Q + 2 + K * certificate_mass p).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros m s qs K Q HK HS HQ.
  1: solve [cbn [replace_certificate certificate_mass]; nia].
  1: solve [cbn [replace_certificate certificate_mass]; specialize (HQ i); nia].
  all: assert (HT : forall i, nodes (transpose s i) <= K)
    by (apply transpose_nodes; assumption).
  all: pose proof (nodes_replace A m s K HK HS) as HA.
  all: try pose proof (nodes_replace B (S m) (transpose s) K HK HT) as HB.
  all: try pose proof (nodes_replace B m s K HK HS) as HB.
  all: try pose proof (nodes_replace t (S m) (transpose s) K HK HT) as Ht.
  all: try pose proof (nodes_replace t m s K HK HS) as Ht.
  all: try pose proof (nodes_replace u m s K HK HS) as Hu.
  all: specialize (IHp m s qs K Q HK HS HQ).
  all: try (pose proof (lift_certificates_mass _ _ s qs A K Q HK HS HQ) as HL;
    specialize (IHq (S m) (transpose s) (lift_certificates s qs A) K
      (Q + 1 + nodes A * K) HK HT HL)).
  all: try specialize (IHq m s qs K Q HK HS HQ).
  all: try pose proof (equality_replace_mass _ e m s K HK HS) as HE.
  all: cbn [replace_certificate certificate_mass] in *; nia.
Qed.

End CertificateMass.
Print Assumptions CertificateMass.certificate_rename_mass.
Print Assumptions CertificateMass.certificate_replace_mass.
