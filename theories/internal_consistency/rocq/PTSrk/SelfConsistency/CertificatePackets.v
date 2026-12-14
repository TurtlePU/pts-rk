(** Checked certificate data used by the explicit-equality compiler. The
    packets contain ordinary six-rule certificates, including a classifier
    certificate; all transports construct new raw certificates. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRenaming CertificateSubstitution CertificateEqualityOperations.

Module CertificatePackets.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations.

Record CertificateFor {n} (G : Ctx nat n) (t A : Term nat n) : Type := {
  raw : Certificate n;
  raw_checked : checked G raw t A
}.
Arguments raw {n G t A} _.
Arguments raw_checked {n G t A} _.

Definition sort_certificate {n} (G : Ctx nat n) i : CertificateFor G (𝓤 i) (𝓤 0).
Proof. refine {| raw := SortRule i |}; repeat split; reflexivity. Defined.
Definition variable_certificate {n} (G : Ctx nat n) i : CertificateFor G (var i) (G !! i).
Proof.
  refine {| raw := VariableRule i (G !! i) |}; split; [apply term_eqb_correct|]; repeat split; reflexivity.
Defined.
Definition product_certificate {n G A B a b}
  (p : @CertificateFor n G A (𝓤 a)) (q : CertificateFor (G & A) B (𝓤 b)) :
  CertificateFor G (Π A B) (𝓤 (Nat.max (S a) b)).
Proof.
  refine {| raw := ProductRule A B a b (raw p) (raw q) |}.
  destruct (raw_checked p) as [HP EP], (raw_checked q) as [HQ EQ].
  split; [|split; reflexivity]. cbn [check]; repeat rewrite andb_true_iff.
  repeat split; try assumption; apply matchesb_correct; assumption.
Defined.
Definition lambda_certificate {n G A B t a}
  (p : @CertificateFor n G A (𝓤 a)) (q : CertificateFor (G & A) t B) :
  CertificateFor G (lam A t) (Π A B).
Proof.
  refine {| raw := AbstractionRule A t B a (raw p) (raw q) |}.
  destruct (raw_checked p) as [HP EP], (raw_checked q) as [HQ EQ].
  split; [|split; reflexivity]. cbn [check]; repeat rewrite andb_true_iff.
  repeat split; try assumption; apply matchesb_correct; assumption.
Defined.
Definition application_certificate {n G A B t u}
  (p : @CertificateFor n G t (Π A B)) (q : CertificateFor G u A) :
  CertificateFor G (app t u) (B ◁ u).
Proof.
  refine {| raw := ApplicationRule t u A B (raw p) (raw q) |}.
  destruct (raw_checked p) as [HP EP], (raw_checked q) as [HQ EQ].
  split; [|split; reflexivity]. cbn [check]; repeat rewrite andb_true_iff.
  repeat split; try assumption; apply matchesb_correct; assumption.
Defined.
Definition conversion_certificate {n G t A B a}
  (p : @CertificateFor n G t A) (q : CertificateFor G B (𝓤 a)) e
  (HE : witnessed e A B) : CertificateFor G t B.
Proof.
  refine {| raw := ConversionRule t A B a (raw p) (raw q) e |}.
  destruct (raw_checked p) as [HP EP], (raw_checked q) as [HQ EQ], HE as [HC [ES ET]].
  split; [|split; reflexivity]. cbn [check]; repeat rewrite andb_true_iff.
  repeat split; try assumption; first [apply matchesb_correct; assumption | apply term_eqb_correct; assumption].
Defined.
Definition weaken_packet {n G t T} (p : @CertificateFor n G t T) A :
  CertificateFor (G & A) (shift t) (shift T).
Proof.
  refine {| raw := rename_certificate (raw p) fsucc |}.
  destruct (raw_checked p) as [HP [ET EA]]. split; [apply weaken_certificate; exact HP|].
  split; [rewrite rename_certificate_subject,ET | rewrite rename_certificate_type,EA]; reflexivity.
Defined.

Definition substitution_certificate {n G A t T u}
  (p : @CertificateFor (S n) (G & A) t T) (q : CertificateFor G u A) :
  CertificateFor G (t ◁ u) (T ◁ u).
Proof.
  set (s := @fin_match (Term nat n) n u (fun i => var i)).
  set (qs := @fin_match (Certificate n) n (raw q) (fun i => raw (variable_certificate G i))).
  refine {| raw := replace_certificate (raw p) s qs |}.
  destruct (raw_checked p) as [HP [ET EA]].
  assert (HS : certificate_substitution (G & A) G s qs).
  { intro i; dependent elimination i as [fzero | fsucc j].
    - change (checked G (raw q) u (replace s (shift A))).
      unfold shift; rewrite replace_rename; change (checked G (raw q) u (replace (fun i => var i) A)).
      rewrite replace_var; exact (raw_checked q).
    - change (checked G (raw (variable_certificate G j)) (var j) (replace s (shift (G !! j)))).
      unfold shift; rewrite replace_rename; change (checked G (raw (variable_certificate G j)) (var j) (replace (fun i => var i) (G !! j))).
      rewrite replace_var; exact (raw_checked (variable_certificate G j)). }
  pose proof (replace_certificate_checked _ (raw p) _ _ _ _ _ HP HS) as H.
  rewrite ET,EA in H; exact H.
Defined.

Definition binder_certificate {n G A A' a t T}
  (pA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (p : CertificateFor (G & A) t T) : CertificateFor (G & A') t T.
Proof.
  set (z := conversion_certificate (variable_certificate (G & A') fzero)
    (weaken_packet pA A') (rename_equality (Symmetry e) fsucc)
    ltac:(destruct HE as [HC [ES ET]]; split;
      [apply rename_equality_checked; exact HC|];
      destruct (rename_equality_endpoints _ (Symmetry e) _ fsucc) as [ESrc ETgt];
      cbn [equality_source equality_target] in ESrc,ETgt; rewrite ESrc,ETgt,ES,ET; auto)).
  set (qs := @fin_match (Certificate (S n)) n (raw z)
    (fun i => raw (variable_certificate (G & A') (fsucc i)))).
  refine {| raw := replace_certificate (raw p) (fun i => var i) qs |}.
  destruct (raw_checked p) as [HP [ET EA]].
  assert (HS : certificate_substitution (G & A) (G & A') (fun i => var i) qs).
  { intro i; rewrite replace_var; dependent elimination i as [fzero | fsucc j].
    - exact (raw_checked z).
    - exact (raw_checked (variable_certificate (G & A') (fsucc j))). }
  pose proof (replace_certificate_checked _ (raw p) _ _ _ _ _ HP HS) as H.
  rewrite !replace_var, ET,EA in H; exact H.
Defined.

Definition ProductParts {n} (G : Ctx nat n) A B :=
  sigT (fun a : nat => sigT (fun b : nat =>
    (CertificateFor G A (𝓤 a) * CertificateFor (G & A) B (𝓤 b))%type)).
Fixpoint extract_product {n} (p : Certificate n) : forall G A B,
  check G p = true -> subject p = Π A B -> ProductParts G A B.
Proof.
  destruct p as [n k|n i T|n T U a b p q|n T t U a p q|n t u T U p q|n t T U a p q e];
    intros G A B HP ES; cbn [subject] in ES; try discriminate.
  - injection ES as ET EU; subst T U.
    cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[HP HQ] EP] EQ]. apply matchesb_correct in EP,EQ.
    exists a,b; split; [exact {| raw := p; raw_checked := conj HP EP |}|
      exact {| raw := q; raw_checked := conj HQ EQ |}].
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[[[[HP HQ] EP] EQ] HE] EX] EY].
    apply matchesb_correct in EP; destruct EP as [ET EA].
    exact (extract_product _ p G A B HP (eq_trans ET ES)).
Defined.
Definition product_parts {n G A B T} (p : @CertificateFor n G (Π A B) T) : ProductParts G A B :=
  extract_product (raw p) G A B (proj1 (raw_checked p)) (proj1 (proj2 (raw_checked p))).

Record TypedPacket {n} (G : Ctx nat n) (t A : Term nat n) : Type := {
  term_certificate : CertificateFor G t A;
  classifier_rank : nat;
  classifier_certificate : CertificateFor G A (𝓤 classifier_rank)
}.
Arguments term_certificate {n G t A} _.
Arguments classifier_rank {n G t A} _.
Arguments classifier_certificate {n G t A} _.

Record EqualityPacket {n} (G : Ctx nat n) (t u A : Term nat n) : Type := {
  left_certificate : CertificateFor G t A;
  right_certificate : CertificateFor G u A;
  equality_rank : nat;
  equality_classifier : CertificateFor G A (𝓤 equality_rank)
}.
Arguments left_certificate {n G t u A} _.
Arguments right_certificate {n G t u A} _.
Arguments equality_rank {n G t u A} _.
Arguments equality_classifier {n G t u A} _.

Definition ContextPacket {n} (G : Ctx nat n) := forall i : Fin n,
  sigT (fun a : nat => CertificateFor G (G !! i) (𝓤 a)).
Definition empty_context : ContextPacket ε := fun i => match i with end.
Definition extend_context {n G A a} (H : @ContextPacket n G) (p : CertificateFor G A (𝓤 a)) :
  ContextPacket (G & A).
Proof.
  intro i; dependent elimination i as [fzero | fsucc j].
  - exists a; exact (weaken_packet p A).
  - destruct (H j) as [b q]; exists b; exact (weaken_packet q A).
Defined.

End CertificatePackets.
Print Assumptions CertificatePackets.binder_certificate.
Print Assumptions CertificatePackets.substitution_certificate.
Print Assumptions CertificatePackets.product_parts.
