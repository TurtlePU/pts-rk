From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A colour is represented by the first symbol in its class.  We only
    compare keys for equality, so an extracted implementation can index
    them without ordering symbols or assigning them numerical codes. *)
Definition equality (A : Type) := forall x y : A, {x = y} + {x <> y}.
(** A finite index retains the first value at each key. Both row caching
    and representative selection use this same operation. *)
Fixpoint index {K V : Type} (eqK : equality K) (rows : list (K * V)) (k : K) :=
  match rows with
  | [] => None
  | (x,v) :: rest => if eqK k x then Some v else index eqK rest k
  end.

Lemma found {K V : Type} (eqK : equality K) (rows : list (K * V)) k v :
  index eqK rows k = Some v -> In (k,v) rows.
Proof.
  induction rows as [|[x y] rows IH]; cbn [index]; [discriminate|].
  destruct (eqK k x); intro E; [left; congruence|right; auto].
Qed.
Lemma present {K V : Type} (eqK : equality K) (rows : list (K * V)) k v :
  In (k,v) rows -> exists w, index eqK rows k = Some w.
Proof.
  induction rows as [|[x y] rows IH]; cbn [index In]; [contradiction|].
  destruct (eqK k x); [eauto|]. intros [E|I]; [congruence|auto].
Qed.

Definition memo {A : Set} {V : Type} (eqA : equality A) (xs : list A) (f : A -> V) :=
  let fetch := index eqA (map (fun x => (x, f x)) xs) in
  fun x => match fetch x with Some v => v | None => f x end.
Lemma memo_eq {A : Set} {V : Type} (eqA : equality A) xs (f : A -> V) x :
  memo eqA xs f x = f x.
Proof.
  unfold memo; destruct (index _ _ _) eqn:E; [|reflexivity].
  apply found in E; apply in_map_iff in E as [y [H _]]; congruence.
Qed.

Section Classes.
Context {A : Set} {K : Type} (eqA : equality A) (eqK : equality K) (xs : list A)
  (all : forall x, In x xs) (key : A -> K).
Definition keys := map (fun x => (key x,x)) xs.
(** The returned function closes over the current colours alone. In
    particular it does not retain graphs or lookup tables from earlier
    passes. Keys are computed once per symbol per pass. *)
Definition by_symbol :=
  let entries := keys in
  let first := index eqK entries in
  index eqA (map (fun e => (snd e, first (fst e))) entries).
Definition classify :=
  let lookup := by_symbol in
  fun x => match lookup x with Some (Some y) => y | _ => x end.

Lemma symbol_lookup x : by_symbol x = Some (index eqK keys (key x)).
Proof.
  unfold by_symbol.
  set (entries := map _ keys).
  assert (I : In (x,index eqK keys (key x)) entries).
  { unfold entries; apply in_map_iff; exists (key x,x); split; [reflexivity|].
    unfold keys; apply in_map_iff; exists x; auto. }
  destruct (present eqA _ _ _ I) as [w E].
  rewrite E; apply found in E; unfold entries in E.
  apply in_map_iff in E as [[k y] [H J]].
  apply in_map_iff in J as [z [G _]]; cbn in H; congruence.
Qed.

Lemma class_key x : key (classify x) = key x.
Proof.
  unfold classify, by_symbol.
  destruct (index eqA _ _) as [[y|]|] eqn:E; try reflexivity.
  apply found in E; apply in_map_iff in E as [[k z] [H J]].
  cbn in H; inversion H; subst z.
  apply in_map_iff in J as [u [U _]]; inversion U; subst.
  match goal with B : index eqK _ _ = Some _ |- _ =>
    apply found in B; apply in_map_iff in B as [t [D _]]; congruence end.
Qed.
Lemma class_eq x y : classify x = classify y <-> key x = key y.
Proof.
  split.
  - intro E; rewrite <- (class_key x), <- (class_key y), E; reflexivity.
  - intro H; unfold classify; rewrite !symbol_lookup, H.
    assert (I : In (key y,y) keys) by (unfold keys; apply in_map_iff; exists y; auto).
    destruct (present eqK _ _ _ I) as [w E]; now rewrite E.
Qed.
End Classes.

(** Iterating a strict refinement can split the alphabet only finitely
    often. Count distinct colours rather than occurrences in the catalog,
    which need not be duplicate-free. *)
Section Refine.
Context {A : Set} (eqA : equality A) (xs : list A) (all : forall x, In x xs).
Variable next : (A -> A) -> A -> A.
Hypothesis finer : forall f x, f (next f x) = f x.
Hypothesis canonical : forall f x, next f (next f x) = next f x.

Definition splits (f g : A -> A) := existsb
  (fun x => if eqA (g x) (g (f x)) then false else true) xs.
Lemma stable f g : splits f g = false -> forall x, g x = g (f x).
Proof.
  intros H x; destruct (eqA (g x) (g (f x))) as [E|N]; [exact E|].
  assert (Y : splits f g = true).
  { apply existsb_exists; exists x; split; [apply all|destruct (eqA _ _); congruence]. }
  congruence.
Qed.
Definition count (f : A -> A) := length (nodup eqA (map f xs)).
Lemma count_le f : count f <= length xs.
Proof.
  unfold count; rewrite <- (length_map f xs).
  apply NoDup_incl_length; [apply NoDup_nodup|intros a H; now apply nodup_In in H].
Qed.
Lemma strict f (idem : forall x, f (f x) = f x) :
  splits f (next f) = true -> count f < count (next f).
Proof.
  intro H; apply existsb_exists in H as [x [_ E]].
  assert (X : next f x <> next f (f x)) by (destruct (eqA _ _); congruence).
  clear E.
  set (g := next f) in *.
  set (ys := nodup eqA (map g xs)).
  assert (member : forall a, In (g a) ys).
  { intro a; apply nodup_In, in_map, all. }
  (* A split supplies two distinct new colours above the same old one.
     Deleting one of them still leaves a surjection onto the old colours. *)
  assert (Surj : incl (nodup eqA (map f xs)) (map f (remove eqA (g x) ys))).
  { intros y Y; apply nodup_In in Y; apply in_map_iff in Y as [a [<- _]].
    apply in_map_iff; destruct (eqA (g x) (g a)) as [E|N].
    - exists (g (f x)); split.
      + unfold g in *; rewrite finer; rewrite <- (finer f a), <- E, finer.
        (* The old colour is itself a representative. *)
        apply idem.
      + apply in_in_remove; [congruence|apply member].
    - exists (g a); split; [apply finer|apply in_in_remove; [congruence|apply member]]. }
  pose proof (NoDup_incl_length (NoDup_nodup eqA (map f xs)) Surj) as L.
  rewrite length_map in L; eapply Nat.le_lt_trans; [exact L|].
  apply remove_length_lt, member.
Qed.

Fixpoint refine (fuel : nat) (f : A -> A) : A -> A :=
  match fuel with
  | 0 => f
  | S k => let g := next f in if splits f g then refine k g else f
  end.

Lemma invariant (P : (A -> A) -> Prop) (step : forall f, P f -> P (next f)) :
  forall k f, P f -> P (refine k f).
Proof.
  induction k as [|k IH]; intros f F; cbn [refine]; [exact F|].
  destruct (splits f (next f)); auto.
Qed.

Theorem fixed k f :
  length xs < count f + k -> (forall x, f (f x) = f x) ->
  let h := refine k f in forall x, next h x = next h (h x).
Proof.
  revert f; induction k as [|k IH]; intros f L I.
  - pose proof (count_le f); lia.
  - cbn [refine]; destruct (splits f (next f)) eqn:E.
    + apply IH; [pose proof (strict f I E); lia|apply canonical].
    + apply stable, E.
Qed.
End Refine.
Print Assumptions fixed.
