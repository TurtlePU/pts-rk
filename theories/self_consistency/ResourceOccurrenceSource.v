(** Literal occurrence origins for the fixed duplication redex.
    All terms are ORIGINAL annotated Syntax.Term. No source typing or resource
    validity is assumed. The inverse observer peels two application nodes and
    never traverses the extracted argument terms. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourcePaths CodeSubstitution.
Import ListNotations.

Module ResourceOccurrenceSource.
Module P := ResourcePaths.ResourcePaths.

Definition duplicate_body {n} (k : Term nat n) : Term nat (S n) :=
  app (app (shift k) (var fzero)) (var fzero).
Definition duplicate_redex {n} (A k u : Term nat n) :=
  app (lam A (duplicate_body k)) u.
Definition duplicate_result {n} (k u : Term nat n) := app (app k u) u.

Lemma subst_shift_exact {n} (t u : Term nat n) : subst (shift t) u = t.
Proof.
  unfold subst, shift; rewrite replace_rename.
  change (replace (fun i => var i) t = t); apply replace_var.
Qed.
Theorem duplicate_substitution {n} (k u : Term nat n) :
  subst (duplicate_body k) u = duplicate_result k u.
Proof.
  unfold duplicate_body, duplicate_result, subst; cbn [replace fin_match].
  change (app (app (subst (shift k) u) u) u = app (app k u) u).
  rewrite subst_shift_exact; reflexivity.
Qed.
Theorem duplicate_beta {n} (A k u : Term nat n) :
  duplicate_redex A k u →ᵝ duplicate_result k u.
Proof.
  unfold duplicate_redex; rewrite <- duplicate_substitution; apply step_beta.
Qed.

Fixpoint at_application {n} (p : P.path) (t : Term nat n) : option (Term nat n) :=
  match p with
  | [] => Some t
  | P.Left :: q => match t with app f _ => at_application q f | _ => None end
  | P.Right :: q => match t with app _ x => at_application q x | _ => None end
  end.
Definition first_origin : P.path := [P.Left; P.Right].
Definition second_origin : P.path := [P.Right].
Definition disjoint (p q : P.path) := forall s t, p ++ s <> q ++ t.
Theorem origins_disjoint : disjoint first_origin second_origin.
Proof. intros s t; discriminate. Qed.
Theorem duplicate_origins {n} (k u : Term nat n) :
  at_application first_origin (duplicate_result k u) = Some u /\
  at_application second_origin (duplicate_result k u) = Some u.
Proof. split; reflexivity. Qed.

Definition split_application {n} (t : Term nat n) :
  option (Term nat n * Term nat n * Term nat n) :=
  match t with app (app k x) y => Some (k,x,y) | _ => None end.
Theorem split_application_exact {n} (t k x y : Term nat n) :
  split_application t = Some (k,x,y) <-> t = app (app k x) y.
Proof.
  split.
  - destruct t; try discriminate; destruct t1; try discriminate.
    intro H; inversion H; reflexivity.
  - intro H; subst; reflexivity.
Qed.

(** The inner lambda's annotation is x itself. Both that annotation and
    the occurrence below the binder are substituted; u is shifted below y. *)
Definition nested_body {n} (k : Term nat n) : Term nat (S n) :=
  lam (var fzero)
    (app (app (shift (shift k)) (var (fsucc fzero))) (var fzero)).
Definition nested_result {n} (k u : Term nat n) : Term nat n :=
  lam u (app (app (shift k) (shift u)) (var fzero)).
Lemma replace_under_binder_shift {m n} (f : Fin m -> Term nat n) t :
  replace (transpose f) (shift t) = shift (replace f t).
Proof.
  unfold shift; rewrite replace_rename, rename_replace.
  apply replace_ext; intro i; reflexivity.
Qed.
Theorem nested_substitution {n} (k u : Term nat n) :
  subst (nested_body k) u = nested_result k u.
Proof.
  unfold nested_body, nested_result, subst; cbn [replace transpose fin_match].
  f_equal; f_equal; f_equal.
  change (replace (transpose (fin_match u (fun i => var i)))
    (shift (shift k)) = shift k).
  rewrite replace_under_binder_shift.
  change (shift (subst (shift k) u) = shift k).
  rewrite subst_shift_exact; reflexivity.
Qed.
Theorem nested_beta {n} (A k u : Term nat n) :
  app (lam A (nested_body k)) u →ᵝ nested_result k u.
Proof. rewrite <- nested_substitution; apply step_beta. Qed.
Theorem nested_bound_variable_preserved {n} (k u : Term nat n) :
  match nested_result k u with
  | lam _ b => at_application second_origin b = Some (var fzero)
  | _ => False
  end.
Proof. reflexivity. Qed.
Theorem nested_free_variable_not_captured (k : Term nat 1) :
  nested_result k (var fzero) =
  lam (var fzero) (app (app (shift k) (var (fsucc fzero))) (var fzero)).
Proof. reflexivity. Qed.

(** The existing raw substitution algorithm, rather than a new operation
    graph with asserted endpoints, computes these same annotated results. *)
Theorem duplicate_raw_substitution {n} (k u : Term nat n) :
  raw_subst (encode_term (duplicate_body k)) (encode_term u) =
  Some (encode_term (duplicate_result k u)).
Proof. rewrite raw_subst_encode, duplicate_substitution; reflexivity. Qed.
Theorem nested_raw_substitution {n} (k u : Term nat n) :
  raw_subst (encode_term (nested_body k)) (encode_term u) =
  Some (encode_term (nested_result k u)).
Proof. rewrite raw_subst_encode, nested_substitution; reflexivity. Qed.

End ResourceOccurrenceSource.
Print Assumptions ResourceOccurrenceSource.duplicate_beta.
Print Assumptions ResourceOccurrenceSource.split_application_exact.
Print Assumptions ResourceOccurrenceSource.origins_disjoint.
Print Assumptions ResourceOccurrenceSource.nested_beta.
Print Assumptions ResourceOccurrenceSource.nested_raw_substitution.
