(** Theorem 3. All arities, including zero, use closed original terms
    with one fixed classifier and the ordinary literal at every input. *)
From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
From PTSrk.Cumulative Require Import Many.
From PTSrk.Cumulative Require Audit FullAudit.

Definition represented (sig : Sort_sig nat) {k} (i : Fin k -> nat) j
    (h : (Fin k -> nat) -> nat) :=
  exists f : Term nat 0, @typ nat sig 0 ε f (domains i (Audit.church j)) /\
    forall m, supply f (fun x => literal (i x) (m x)) =ᵝ literal j (h m).

(** Polynomial pieces are chosen before the numerical values. A position
    is live when it has output rank and its numeral is positive. *)
Definition class_of {k} (i : Fin k -> nat) j (h : (Fin k -> nat) -> nat) :=
  forall mask : Fin k -> bool, exists p : Counts.polynomial k,
    forall m : Fin k -> nat,
    let y := fun x => if Nat.eqb (i x) j then m x else 0 in
    (forall x, mask x = negb (Nat.eqb (y x) 0)) -> h m = evaluate p y.

Theorem classification {k} (i : Fin k -> nat) j h :
  (forall x, i x <= j) ->
  (represented RankSorts i j h <-> class_of i j h) /\
  (represented Audit.raised i j h <-> class_of i j h) /\
  (represented FullAudit.full i j h <-> class_of i j h).
Proof.
  intro ranks.
  assert (up : represented RankSorts i j h -> represented Audit.raised i j h).
  { intros [f [hf run]]. exists f. split; [apply embed |]; assumption. }
  assert (further : represented Audit.raised i j h -> represented FullAudit.full i j h).
  { intros [f [hf run]]. exists f. split; [apply extend |]; assumption. }
  pose proof (Polynomial.Unrestricted.tuple_bound i j h ranks) as upper.
  pose proof (Many.realize i j h) as lower.
  split; [|split]; split.
  - intro h0. exact (upper (further (up h0))).
  - exact lower.
  - intro h0. exact (upper (further h0)).
  - intro h0. exact (up (lower h0)).
  - exact upper.
  - intro h0. exact (further (up (lower h0))).
Qed.

Theorem equal_ranks {k} j (h : (Fin k -> nat) -> nat) :
  let i := fun _ : Fin k => j in
  (represented RankSorts i j h <-> pieces h) /\
  (represented Audit.raised i j h <-> pieces h) /\
  (represented FullAudit.full i j h <-> pieces h).
Proof.
  intro i. rewrite <- (uniform j h).
  apply classification. intro v. reflexivity.
Qed.

Theorem independent {k} (i : Fin k -> nat) j h :
  (forall x, i x <= j) -> represented FullAudit.full i j h ->
  forall u v, (forall x, i x = j -> u x = v x) -> h u = h v.
Proof.
  intros ranks rep. apply (ignore_lower i j h).
  exact (Polynomial.Unrestricted.tuple_bound i j h ranks rep).
Qed.

Theorem rank_gain {k} (i : Fin k -> nat) j h :
  (forall x, i x < j) ->
  (represented FullAudit.full i j h <-> exists c, forall m, h m = c).
Proof.
  intro lt. assert (le : forall x, i x <= j) by (intro x; specialize (lt x); lia).
  split.
  - intro rep. exists (h (fun _ => 0)). intro m.
    apply (independent i j h le rep). intro x. specialize (lt x). lia.
  - intros [c hc]. apply (proj2 (proj2 (proj2 (classification i j h le)))).
    intro mask. exists (number c). intros m y _. exact (hc m).
Qed.

(** A binary regression with a genuine cross-term and a different
    polynomial on the x=0 axis. Index zero is y, the last input. *)
Definition example_tree : tree 2 :=
  let x := @fsucc 1 fzero in
  let y := factor fzero (number 1) in
  branch x (leaf (factor x y)) (leaf y).

Theorem binary j :
  let N := Audit.church j in
  let t := Many.program (fun _ => j) j example_tree in
  @typ nat RankSorts 0 ε t (arrow N (arrow N N)) /\
  forall x y, t $ literal j x $ literal j y =ᵝ
    literal j (if Nat.eqb x 0 then y else x * y).
Proof.
  intros N t. split.
  - exact (Many.program_typed (fun _ => j) j example_tree).
  - intros x y. pose (m := fin_match y (fun _ : Fin 1 => x)).
    pose proof (Many.program_runs (fun _ => j) j example_tree m) as h.
    unfold visible, clock in h. rewrite Nat.eqb_refl in h.
    change (t $ literal j x $ literal j y =ᵝ
      literal j (if positive x then x * (y * 1) else y * 1)) in h.
    rewrite Nat.mul_1_r in h. destruct x; exact h.
Qed.

Print Assumptions classification.
Print Assumptions equal_ranks.
Print Assumptions independent.
Print Assumptions rank_gain.
Print Assumptions binary.
