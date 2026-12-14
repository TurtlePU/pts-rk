(** Finite case splits for Church functions. A leaf is a multivariate
    polynomial with natural coefficients. The split checks only whether
    the designated input is zero, never the size of a positive value. *)
From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.Cumulative Require Export Arity.

Inductive tree (k : nat) :=
| leaf (p : polynomial k)
| branch (v : Fin k) (yes no : tree k).
Arguments leaf {_} _.
Arguments branch {_} _ _ _.

Fixpoint run {k} (t : tree k) (m : Fin k -> nat) :=
  match t with
  | leaf p => evaluate p m
  | branch v yes no => if positive (m v) then run yes m else run no m
  end.

(** Starting with a polynomial for each pattern, build one finite tree.
    R records decisions previously taken. Only finite binary splitting
    is involved, even when the polynomial choices are given in Prop. *)
Section Selection.
Context {k : nat} (i : Fin k -> nat) (j : nat) (h : (Fin k -> nat) -> nat).

Lemma assemble {n} (vars : Fin n -> Fin k) (R : (Fin k -> nat) -> Prop) :
  (forall mask : Fin n -> bool, exists p,
    forall m, R m -> (forall x, mask x = positive (visible i j m (vars x))) ->
      h m = evaluate p (visible i j m)) ->
  exists t, forall m, R m -> h m = run t (visible i j m).
Proof.
  revert R. induction n as [|n ih]; intros R pieces.
  - destruct (pieces (fun _ => false)) as [p hp]. exists (leaf p).
    intros m hr. apply hp; [assumption | intro x; dependent elimination x].
  - assert (sub : forall b, exists t, forall m,
         R m /\ b = positive (visible i j m (vars fzero)) -> h m = run t (visible i j m)).
    { intro b. apply (ih (tail vars)). intro rest.
      destruct (pieces (fin_match b rest)) as [p hp]. exists p.
      intros m [hr hb] fit. apply hp; [assumption |].
      intro x. dependent elimination x as [fzero | fsucc x]; [exact hb | exact (fit x)]. }
    destruct (sub true) as [yes hy], (sub false) as [no hn].
    exists (branch (vars fzero) yes no). intros m hr. cbn [run].
    destruct (positive (visible i j m (vars fzero))) eqn:e;
      [apply hy | apply hn]; split; auto.
Qed.

Theorem select : by_pattern i j h ->
    exists t, forall m, h m = run t (visible i j m).
Proof.
  intro pieces. destruct (assemble (fun v => v) (fun _ => True)) as [t ok].
  - intro mask. destruct (pieces mask) as [p hp]. exists p.
    intros m _ fit. exact (hp m fit).
  - exists t. intro m. exact (ok m I).
Qed.
End Selection.

(** Coordinates below the output rank can be varied independently.
    In particular strict rank gain in every coordinate forces constancy. *)
Lemma evaluate_ext {k} (p : polynomial k) u v :
  (forall x, u x = v x) -> evaluate p u = evaluate p v.
Proof. intro e. induction p; cbn; congruence. Qed.

Theorem ignore_lower {k} (i : Fin k -> nat) j h :
  by_pattern i j h -> forall u v, (forall x, i x = j -> u x = v x) -> h u = h v.
Proof.
  intros parts u v same.
  assert (e : forall x, visible i j u x = visible i j v x).
  { intro x. unfold visible, clock. destruct (Nat.eqb (i x) j) eqn:q; [|reflexivity].
    apply same, Nat.eqb_eq. assumption. }
  destruct (parts (fun x => positive (visible i j u x))) as [p hp].
  rewrite (hp u), (hp v); [apply evaluate_ext, e |intro x; rewrite e; reflexivity | intro; reflexivity].
Qed.

Definition pieces {k} (h : (Fin k -> nat) -> nat) :=
  forall mask, exists p, forall m, pattern mask m -> h m = evaluate p m.

Lemma uniform {k} j (h : (Fin k -> nat) -> nat) :
  by_pattern (fun _ => j) j h <-> pieces h.
Proof.
  unfold by_pattern, pieces, visible, clock. rewrite Nat.eqb_refl. reflexivity.
Qed.

Print Assumptions select.
Print Assumptions ignore_lower.
