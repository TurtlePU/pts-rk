From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting.

(** Transport an arbitrary simultaneous substitution past k new atom binders.
    Scoped terms and substitutions are those of the annotated PTS kernel. *)
Fixpoint under {m n} (k : nat) (sigma : Fin m -> Term nat n)
  : Fin (k + m) -> Term nat (k + n) :=
  match k with
  | 0 => sigma
  | S j => transpose (under j sigma)
  end.

Lemma replace_shift {m n} (sigma : Fin m -> Term nat n) (t : Term nat m) :
  replace (transpose sigma) (shift t) = shift (replace sigma t).
Proof. unfold shift. rewrite replace_rename, rename_replace. reflexivity. Qed.

Theorem under_weaken {m n} k (sigma : Fin m -> Term nat n) (t : Term nat m) :
  replace (under k sigma) (rename (@up k m) t) =
  rename (@up k n) (replace sigma t).
Proof.
  induction k as [|k IH].
  - cbn [under up]. now rewrite !rename_id.
  - rewrite <- !shift_up.
    change (replace (transpose (under k sigma)) (shift (rename (@up k m) t)) =
            shift (rename (@up k n) (replace sigma t))).
    now rewrite replace_shift, IH.
Qed.

Definition one {n} (A F Q : Term nat n) :=
  lam A (app (app (shift F) (var fzero)) (shift Q)).

Theorem one_replace {m n} (sigma : Fin m -> Term nat n) (A F Q : Term nat m) :
  replace sigma (one A F Q) = one (replace sigma A) (replace sigma F) (replace sigma Q).
Proof. unfold one. cbn [replace]. now rewrite !replace_shift. Qed.

(** [wr] skips the slot with [d] younger variables. A term from the smaller
    context cannot acquire a dependence on that slot under substitution. *)
Lemma push_wr {n} d (u : Term nat n) (i : Fin (d + n)) :
  @push nat d n u (@wr d n i) = var i.
Proof.
  induction d as [|d IH].
  - reflexivity.
  - dependent elimination i as [fzero | fsucc i].
    + reflexivity.
    + change (shift (push u (@wr d n i)) = var (fsucc i)).
      now rewrite IH.
Qed.

Theorem erase_excluded {n} d (t : Term nat (d + n)) (u : Term nat n) :
  subst_at (rename (@wr d n) t) u = t.
Proof.
  unfold subst_at. rewrite replace_rename. transitivity (replace (fun i => var i) t).
  - apply replace_ext, push_wr.
  - apply replace_var.
Qed.

(** Two simultaneous environments may differ arbitrarily at the excluded slot. *)
Theorem agree_off {n m} d (t : Term nat (d + n))
    (s r : Fin (S (d + n)) -> Term nat m)
    (agree : forall i, s (@wr d n i) = r (@wr d n i)) :
  replace s (rename (@wr d n) t) = replace r (rename (@wr d n) t).
Proof. rewrite !replace_rename. now apply replace_ext. Qed.

Theorem one_open {n} (F Q u : Term nat n) :
  subst (app (app (shift F) (var fzero)) (shift Q)) u = app (app F u) Q.
Proof.
  change (app (app (@subst_at nat 0 n (rename (@wr 0 n) F) u) u)
              (@subst_at nat 0 n (rename (@wr 0 n) Q) u) = app (app F u) Q).
  now rewrite !erase_excluded.
Qed.

(** The retained atom may be on either side of the excluded slot. *)
Theorem retained_atom {n} d (F Q : Term nat (d + n)) (x : Fin (d + n)) (u : Term nat n) :
  @subst_at nat d n (app (app (rename (@wr d n) F) (var (@wr d n x))) (rename (@wr d n) Q)) u =
  app (app F (var x)) Q.
Proof. exact (erase_excluded d (app (app F (var x)) Q) u). Qed.

(** A transparent source definition with its own dummy [d]. Under [d] the
    first argument is [P x] from the surrounding scope; the atom in [atom d]
    is genuinely bound here. The proof uses the kernel's contextual beta steps. *)
Module Wrap.

Definition inside {n} (D All join atom r q : Term nat n) : Term nat n :=
  app All (lam D
    (app (app (shift join) (shift r))
         (app (app (shift join) (shift q)) (app (shift atom) (var fzero))))).

Definition second {n} (D W All join atom r : Term nat n) : Term nat n :=
  lam W (inside (shift D) (shift All) (shift join) (shift atom) (shift r) (var fzero)).

Definition wrap {n} (D W All join atom : Term nat n) : Term nat n :=
  lam W (second (shift D) (shift W) (shift All) (shift join) (shift atom) (var fzero)).

Local Lemma inside_replace {m n} (s : Fin m -> Term nat n) (D All join atom r q : Term nat m) :
  replace s (inside D All join atom r q) =
  inside (replace s D) (replace s All) (replace s join) (replace s atom) (replace s r) (replace s q).
Proof. unfold inside. cbn [replace]. now rewrite !replace_shift. Qed.

Local Lemma second_replace {m n} (s : Fin m -> Term nat n) (D W All join atom r : Term nat m) :
  replace s (second D W All join atom r) =
  second (replace s D) (replace s W) (replace s All) (replace s join) (replace s atom) (replace s r).
Proof.
  unfold second. cbn [replace].
  now rewrite inside_replace, !replace_shift.
Qed.

Local Lemma wrap_replace {m n} (s : Fin m -> Term nat n) (D W All join atom : Term nat m) :
  replace s (wrap D W All join atom) =
  wrap (replace s D) (replace s W) (replace s All) (replace s join) (replace s atom).
Proof.
  unfold wrap. cbn [replace].
  now rewrite second_replace, !replace_shift.
Qed.

Local Lemma shift_as_replace {n} (t : Term nat n) :
  shift t = replace (fun i => var (fsucc i)) t.
Proof. unfold shift. rewrite <- (replace_var (rename (fun i => fsucc i) t)) at 1. apply replace_rename. Qed.

Local Lemma drop_shift {n} (u t : Term nat n) :
  replace (fin_match u (fun i => var i)) (shift t) = t.
Proof. exact (erase_excluded 0 t u). Qed.

Local Lemma first_step {n} (D W All join atom r : Term nat n) :
  app (wrap D W All join atom) r →ᵝ second D W All join atom r.
Proof.
  replace (second D W All join atom r) with
    (subst (second (shift D) (shift W) (shift All) (shift join) (shift atom) (var fzero)) r).
  - apply step_beta.
  - unfold subst. now rewrite second_replace, !drop_shift.
Qed.

Local Lemma second_step {n} (D W All join atom r q : Term nat n) :
  app (second D W All join atom r) q →ᵝ inside D All join atom r q.
Proof.
  replace (inside D All join atom r q) with
    (subst (inside (shift D) (shift All) (shift join) (shift atom) (shift r) (var fzero)) q).
  - apply step_beta.
  - unfold subst. now rewrite inside_replace, !drop_shift.
Qed.

Theorem expand {n} (D W All join atom P Q : Term nat n) :
  app All (lam D (app (app (shift (wrap D W All join atom))
                            (app (shift P) (var fzero))) (shift Q))) ↠ᵝ
  app All (lam D (app (shift All) (lam (shift D)
    (app (app (shift (shift join)) (app (shift (shift P)) (var (fsucc fzero))))
         (app (app (shift (shift join)) (shift (shift Q)))
              (app (shift (shift atom)) (var fzero))))))).
Proof.
  rewrite (shift_as_replace (wrap D W All join atom)), wrap_replace, <- !shift_as_replace.
  eapply rtc_step.
  - apply step_app_right, step_lam_right, step_app_left, first_step.
  - apply rtc_in, step_app_right, step_lam_right.
    exact (second_step (shift D) (shift W) (shift All) (shift join) (shift atom)
             (app (shift P) (var fzero)) (shift Q)).
Qed.

(** The emitted definition retains [x] as an argument and abstracts over the
    unary family [p] itself. [second] supplies the last binder [q] and [inside]
    supplies the fresh dummy [d]. *)
Definition family_argument {n} (D W All join atom x : Term nat n) :=
  lam (Π D (shift W))
      (second (shift D) (shift W) (shift All) (shift join) (shift atom)
              (app (var fzero) (shift x))).

Definition emitted {n} (D W All join atom : Term nat n) :=
  lam D (family_argument (shift D) (shift W) (shift All) (shift join) (shift atom)
                         (var fzero)).

Local Lemma family_replace {m n} (s : Fin m -> Term nat n) (D W All join atom x : Term nat m) :
  replace s (family_argument D W All join atom x) =
  family_argument (replace s D) (replace s W) (replace s All)
                  (replace s join) (replace s atom) (replace s x).
Proof.
  unfold family_argument. cbn [replace]. rewrite second_replace.
  cbn [replace]. now rewrite !replace_shift.
Qed.

Local Lemma emitted_replace {m n} (s : Fin m -> Term nat n) (D W All join atom : Term nat m) :
  replace s (emitted D W All join atom) =
  emitted (replace s D) (replace s W) (replace s All) (replace s join) (replace s atom).
Proof. unfold emitted. cbn [replace]. now rewrite family_replace, !replace_shift. Qed.

Theorem expand_emitted {n} (D W All join atom P Q : Term nat n) :
  app All (lam D
    (app (app (app (shift (emitted D W All join atom)) (var fzero))
              (lam (shift D) (app (shift (shift P)) (var fzero))))
         (shift Q))) ↠ᵝ
  app All (lam D (app (shift All) (lam (shift D)
    (app (app (shift (shift join)) (app (shift (shift P)) (var (fsucc fzero))))
         (app (app (shift (shift join)) (shift (shift Q)))
              (app (shift (shift atom)) (var fzero))))))).
Proof.
  rewrite (shift_as_replace (emitted D W All join atom)), emitted_replace, <- !shift_as_replace.
  eapply rtc_step.
  { apply step_app_right, step_lam_right, step_app_left, step_app_left, step_beta. }
  unfold subst at 1. rewrite family_replace, !drop_shift.
  eapply rtc_step.
  { apply step_app_right, step_lam_right, step_app_left, step_beta. }
  unfold subst at 1. rewrite second_replace, !drop_shift. cbn [replace fin_match].
  eapply rtc_step.
  { apply step_app_right, step_lam_right, second_step. }
  apply rtc_in, step_app_right, step_lam_right.
  unfold inside. apply step_app_right, step_lam_right, step_app_left, step_app_right.
  rewrite drop_shift.
  change (shift (app (lam (shift D) (app (shift (shift P)) (var fzero))) (var fzero))
          →ᵝ shift (app (shift P) (var fzero))).
  apply rename_step.
  replace (app (shift P) (var fzero)) with
    (subst (app (shift (shift P)) (var fzero)) (var fzero)).
  - apply step_beta.
  - unfold subst. cbn [replace]. now rewrite drop_shift.
Qed.

End Wrap.

Print Assumptions under_weaken.
Print Assumptions one_replace.
Print Assumptions one_open.
Print Assumptions erase_excluded.
Print Assumptions agree_off.
Print Assumptions retained_atom.
Print Assumptions Wrap.expand.
Print Assumptions Wrap.expand_emitted.
