(** A raw boundary for inversion of the bottom-up greedy reducer. Both
    immediate children have finite accepted positive certificates, and one
    greedy round returns a certified identity, but their application has no
    accepted positive certificate. No original typing derivation is supplied:
    this refutes the typing-free shortcut, not a typed quantitative theorem. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates.

Module PositiveNormalizationGreedyBoundary.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Definition identity {n} : Term nat n := lam (𝓤 0) (var fzero).
Definition diagonal {n} : Term nat n :=
  lam (𝓤 0) (app (var fzero) (var fzero)).
Definition erase_diagonal {n} : Term nat n :=
  lam (𝓤 0) (app (lam (𝓤 0) (@identity (S (S n))))
    (app (var fzero) (var fzero))).
Definition omega : Term nat 0 := app diagonal diagonal.
Definition discarded_omega : Term nat 0 :=
  app (lam (𝓤 0) (@identity 1)) omega.
Definition bad_application : Term nat 0 := app erase_diagonal diagonal.

Definition sort_certificate := NAtomic ASort.
Definition variable_certificate := NAtomic AVar.
Definition identity_certificate := NLambda sort_certificate variable_certificate.
Definition diagonal_body_certificate :=
  NAtomic (AApplication AVar variable_certificate).
Definition diagonal_certificate := NLambda sort_certificate diagonal_body_certificate.
Definition erase_diagonal_certificate := NLambda sort_certificate
  (NExpand (WBeta sort_certificate diagonal_body_certificate) identity_certificate).

Theorem identity_accepted n : checkN (@identity n) identity_certificate = true.
Proof. reflexivity. Qed.
Theorem diagonal_accepted n : checkN (@diagonal n) diagonal_certificate = true.
Proof. reflexivity. Qed.
Theorem erase_diagonal_accepted n :
  checkN (@erase_diagonal n) erase_diagonal_certificate = true.
Proof. reflexivity. Qed.

Theorem greedy_bad_application : greedy bad_application = identity.
Proof. reflexivity. Qed.
Corollary greedy_bad_application_accepted :
  checkN (greedy bad_application) identity_certificate = true.
Proof. reflexivity. Qed.

Lemma atomic_redex_false n (A : Term nat n) b u a :
  checkA (app (lam A b) u) a = false.
Proof. destruct a; try reflexivity. destruct a; reflexivity. Qed.

Theorem omega_rejected : forall d, checkN omega d = false.
Proof.
  fix IH 1; intro d; destruct d as [a | da db | w q].
  - apply atomic_redex_false.
  - reflexivity.
  - destruct w as [da du | w].
    + change (checkW omega (WBeta da du) && checkN omega q = false).
      rewrite IH. apply andb_false_r.
    + destruct w; reflexivity.
Qed.

Theorem discarded_omega_rejected d : checkN discarded_omega d = false.
Proof.
  destruct d as [a | da db | w q].
  - apply atomic_redex_false.
  - reflexivity.
  - destruct w as [da du | w].
    + change ((checkN (𝓤 0 : Term nat 0) da && checkN omega du) &&
        checkN (@identity 0) q = false).
      rewrite omega_rejected, andb_false_r. reflexivity.
    + destruct w; reflexivity.
Qed.

Theorem bad_application_rejected d : checkN bad_application d = false.
Proof.
  destruct d as [a | da db | w q].
  - apply atomic_redex_false.
  - reflexivity.
  - destruct w as [da du | w].
    + change (checkW bad_application (WBeta da du) &&
        checkN discarded_omega q = false).
      rewrite discarded_omega_rejected. apply andb_false_r.
    + destruct w; reflexivity.
Qed.

Theorem raw_greedy_boundary :
  checkN (@erase_diagonal 0) erase_diagonal_certificate = true /\
  checkN (@diagonal 0) diagonal_certificate = true /\
  checkN (greedy bad_application) identity_certificate = true /\
  (forall d, checkN bad_application d = false).
Proof.
  split; [apply erase_diagonal_accepted |].
  split; [apply diagonal_accepted |].
  split; [apply greedy_bad_application_accepted | apply bad_application_rejected].
Qed.

Corollary no_raw_child_greedy_bridge :
  ~ (forall (f u : Term nat 0),
      (exists df, checkN f df = true) ->
      (exists du, checkN u du = true) ->
      (exists dq, checkN (greedy (app f u)) dq = true) ->
      exists d, checkN (app f u) d = true).
Proof.
  intro H.
  destruct (H erase_diagonal diagonal
    (ex_intro _ erase_diagonal_certificate (erase_diagonal_accepted 0))
    (ex_intro _ diagonal_certificate (diagonal_accepted 0))
    (ex_intro _ identity_certificate greedy_bad_application_accepted)) as [d HD].
  change (checkN bad_application d = true) in HD.
  rewrite bad_application_rejected in HD. discriminate.
Qed.

End PositiveNormalizationGreedyBoundary.
Print Assumptions PositiveNormalizationGreedyBoundary.raw_greedy_boundary.
Print Assumptions PositiveNormalizationGreedyBoundary.no_raw_child_greedy_bridge.
