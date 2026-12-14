(** A raw equality certificate with its checked endpoints. All operations
    retain the original EqualityCode representation. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateEqualityOperations
  CertificateRenaming CertificateSubstitution.
Import NativeProofCodes.NativeProofCodes CertificateEqualityOperations.CertificateEqualityOperations.

Definition equation {n} (s t : Term nat n) := {e : EqualityCode n | witnessed e s t}.

Definition identical {n} (t : Term nat n) : equation t t.
Proof. exists (Refl t); repeat split; reflexivity. Defined.

Definition reverse {n} {s t : Term nat n} (E : equation s t) : equation t s.
Proof. exists (Symmetry (proj1_sig E)); apply symmetry_witnessed, (proj2_sig E). Defined.

Definition compose {n} {s t u : Term nat n} (E : equation s t) (F : equation t u) : equation s u.
Proof.
  exists (Transitivity (proj1_sig E) (proj1_sig F)).
  eapply trans_witnessed; [exact (proj2_sig E)|exact (proj2_sig F)].
Defined.

Definition contract {n} A (s : Term nat (S n)) u : equation (app (lam A s) u) (subst s u).
Proof. exists (Reduce (Contract A s u)); repeat split; reflexivity. Defined.

Definition lifted {m n} (f : Term nat m -> Term nat n) (position : StepCode m -> StepCode n)
  (source : forall p, step_source (position p) = f (step_source p))
  (target : forall p, step_target (position p) = f (step_target p))
  {s t} (E : equation s t) : equation (f s) (f t).
Proof.
  exists (lift_equality f position (proj1_sig E)); apply lift_witnessed; [exact source|exact target|exact (proj2_sig E)].
Defined.

Definition operator {n} {s t : Term nat n} u (E : equation s t) : equation (app s u) (app t u) :=
  lifted (fun g => app g u) (fun p => AppLeft p u) (fun _ => eq_refl) (fun _ => eq_refl) E.
Definition operand {n} (f : Term nat n) {s t} (E : equation s t) : equation (app f s) (app f t) :=
  lifted (app f) (AppRight f) (fun _ => eq_refl) (fun _ => eq_refl) E.
Definition lambda_body {n} (A : Term nat n) {s t} (E : equation s t) : equation (lam A s) (lam A t) :=
  lifted (lam A) (LamRight A) (fun _ => eq_refl) (fun _ => eq_refl) E.

Definition renamed {m n} (f : Fin m -> Fin n) {s t} (E : equation s t) :
  equation (rename f s) (rename f t).
Proof.
  destruct E as [e [H [<- <-]]]; exists (CertificateRenaming.rename_equality e f); split.
  - apply CertificateRenaming.rename_equality_checked, H.
  - apply CertificateRenaming.rename_equality_endpoints.
Defined.

Definition substituted {m n} (f : Fin m -> Term nat n) {s t} (E : equation s t) :
  equation (replace f s) (replace f t).
Proof.
  destruct E as [e [H [<- <-]]]; exists (CertificateSubstitution.replace_equality e f); split.
  - apply CertificateSubstitution.replace_equality_checked, H.
  - apply CertificateSubstitution.replace_equality_endpoints.
Defined.
