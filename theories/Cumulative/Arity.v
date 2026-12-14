(** A finite telescope of ordinary Church inputs. As in PTSrk's
    de Bruijn syntax, index zero is the last argument supplied. *)
From Stdlib Require Import PeanoNat.
From Equations Require Import Equations.
From PTSrk.Cumulative Require Export Counts.
From PTSrk Require Import Ranks.

Definition tail {k A} (v : Fin (S k) -> A) (x : Fin k) := v (fsucc x).

Fixpoint declarations {k} : (Fin k -> nat) -> Ctx nat k :=
  match k with
  | 0 => fun _ => ε
  | S l => fun i => declarations (tail i) & numeral_type (i fzero)
  end.

Fixpoint domains {k} : (Fin k -> nat) -> Term nat 0 -> Term nat 0 :=
  match k with
  | 0 => fun _ T => T
  | S l => fun i T => domains (tail i) (arrow (numeral_type (i fzero)) T)
  end.

Definition signature {k} (i : Fin k -> nat) j := domains i (numeral_type j).

Fixpoint supply {k n} : Term nat n -> (Fin k -> Term nat n) -> Term nat n :=
  match k with
  | 0 => fun f _ => f
  | S l => fun f xs => supply f (tail xs) $ xs fzero
  end.

Definition inputs {k n} (i m : Fin k -> nat) (v : Fin k) : Term nat n :=
  literal (i v) (m v).

Definition represents (sig : Sort_sig nat) {k} (i : Fin k -> nat) (j : nat)
    (h : (Fin k -> nat) -> nat) :=
  exists f, @typ nat sig 0 ε f (signature i j) /\
    forall m, supply f (inputs i m) =ᵝ literal j (h m).

(** One polynomial per zero pattern after the unobservable coordinates
    have been set to zero. This uses no extensionality or choice axiom. *)
Definition by_pattern {k} (i : Fin k -> nat) j (h : (Fin k -> nat) -> nat) :=
  forall mask, exists p, forall m,
    pattern mask (visible i j m) -> h m = evaluate p (visible i j m).

Definition empty_env {n} (x : Fin 0) : Term nat n := match x with end.
Definition closed {n} (t : Term nat 0) : Term nat n := replace empty_env t.

Lemma numeral_subst {n l} (r : Fin n -> Term nat l) i :
  replace r (numeral_type i) = numeral_type i.
Proof. reflexivity. Qed.

Lemma literal_subst {n l} (r : Fin n -> Term nat l) i m :
  replace r (literal i m) = literal i m.
Proof. unfold literal. cbn [replace]. rewrite replace_times. reflexivity. Qed.

Lemma closed_empty (t : Term nat 0) : @closed 0 t = t.
Proof.
  unfold closed. transitivity (replace (fun x => var x) t); [|apply replace_var].
  apply replace_ext. intro x. dependent elimination x.
Qed.

Lemma closed_subst {n l} (r : Fin n -> Term nat l) t :
  replace r (closed t) = closed t.
Proof. unfold closed. rewrite replace_replace. apply replace_ext. intro x. dependent elimination x. Qed.

Lemma closed_shift {n} t : shift (@closed n t) = closed t.
Proof. unfold closed, shift. rewrite rename_replace. apply replace_ext. intro x. dependent elimination x. Qed.

Lemma closed_arrow {n} i T : @closed n (arrow (numeral_type i) T) =
  arrow (numeral_type i) (closed T).
Proof.
  unfold arrow, closed. cbn [replace]. rewrite numeral_subst. f_equal.
  unfold shift. rewrite replace_rename, rename_replace. apply replace_ext.
  intro x. dependent elimination x.
Qed.

Lemma declaration {k} (i : Fin k -> nat) v :
  declarations i !! v = numeral_type (i v).
Proof.
  induction k as [|k ih]; [dependent elimination v |].
  dependent elimination v as [fzero | fsucc x]; [reflexivity |].
  change (shift (declarations (tail i) !! x) = numeral_type (i (fsucc x))).
  rewrite ih. reflexivity.
Qed.

Lemma supply_replace {k n l} (r : Fin n -> Term nat l) f (xs : Fin k -> Term nat n) :
  replace r (supply f xs) = supply (replace r f) (fun v => replace r (xs v)).
Proof. induction k as [|k ih]; [reflexivity |]. cbn [supply replace]. rewrite ih. reflexivity. Qed.

Lemma supply_ext {k n} f (xs ys : Fin k -> Term nat n) :
  (forall v, xs v = ys v) -> supply f xs = supply f ys.
Proof.
  induction k as [|k ih]; [reflexivity |].
  intro e. cbn [supply]. f_equal; [apply ih; intro; apply e | apply e].
Qed.

Lemma supply_typed (sig : Sort_sig nat) {k n} (G : Ctx nat n)
    (i : Fin k -> nat) f xs T :
  @typ nat sig _ G f (closed (domains i T)) ->
  (forall v, @typ nat sig _ G (xs v) (numeral_type (i v))) ->
  @typ nat sig _ G (supply f xs) (closed T).
Proof.
  revert T. induction k as [|k ih]; [auto |].
  intros T ht hv.
  pose proof (ih (tail i) (tail xs) (arrow (numeral_type (i fzero)) T) ht
      (fun x => hv (fsucc x))) as h.
  rewrite closed_arrow in h.
  pose proof (@typ_app nat sig _ G _ (shift (closed T)) _ _ h (hv fzero)) as a.
  rewrite shift_plug in a. exact a.
Qed.

(** Closing the same declarations, in reverse order, gives a curried
    term with a beta equation at every tuple, including the empty one. *)
Fixpoint abstract_inputs {k} : (Fin k -> nat) -> Term nat k -> Term nat 0 :=
  match k with
  | 0 => fun _ t => t
  | S l => fun i t => abstract_inputs (tail i) (lam (numeral_type (i fzero)) t)
  end.

Lemma abstract_typed {k} (i : Fin k -> nat) t T :
  old (declarations i) t (closed T) ->
  old ε (abstract_inputs i t) (domains i T).
Proof.
  revert t T. induction k as [|k ih]; intros t T ht.
  - rewrite closed_empty in ht. exact ht.
  - cbn [domains abstract_inputs]. apply ih. rewrite closed_arrow.
    eapply typ_λ with (ℓ:=S (S (i fzero))); [apply numeral_formed |].
    rewrite closed_shift. exact ht.
Qed.

Lemma equal_beta {n} (t u : Term nat n) : t = u -> t =ᵝ u.
Proof. intros ->. reflexivity. Qed.

Lemma abstract_runs {k} (i : Fin k -> nat) t (xs : Fin k -> Term nat 0) :
  supply (abstract_inputs i t) xs =ᵝ replace xs t.
Proof.
  induction k as [|k ih].
  - cbn [abstract_inputs supply]. symmetry. rewrite <- (replace_var _ _ t) at 2.
    apply equal_beta. apply replace_ext. intro x. dependent elimination x.
  - cbn [abstract_inputs supply].
    transitivity (replace (tail xs) (lam (numeral_type (i fzero)) t) $ xs fzero).
    + apply app_congr, ih.
    + cbn [replace]. transitivity (replace (transpose (tail xs)) t ◁ xs fzero).
      * apply eq_in, step_beta.
      * rewrite plug. apply equal_beta. apply replace_ext. intro x. dependent elimination x; reflexivity.
Qed.
