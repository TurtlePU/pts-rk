From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortFusion.
From PTSrk.ExplicitPTS.research Require Import RadixPartitionRefinement.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Definition pair_eq {A B : Type} (a : equality A) (b : equality B) : equality (A * B).
Proof. unfold equality; decide equality. Defined.
Definition opt_eq {A : Set} (a : equality A) : equality (option A).
Proof. unfold equality; decide equality. Defined.

Section Minimize.
Context {L : Set} (eqL : equality L).
Fixpoint term_eq {X : Set} (e : equality X) (t u : term@{Set Set} L X) {struct t} :
  {t = u} + {t <> u}.
Proof.
  decide equality. apply list_eq_dec, term_eq, e.
Defined.
(* The graph index changes below [fresh]. Expose one layer at a fixed
   index so equality can recurse with the extended wire type. *)
Definition layer (X : Set) :=
  (unit + (term@{Set Set} L X * term@{Set Set} L X) + (graph@{Set Set Set Set} L X * graph@{Set Set Set Set} L X) + graph@{Set Set Set Set} L (option X))%type.
Definition view {X : Set} (g : graph@{Set Set Set Set} L X) : layer X :=
  match g in graph _ Y return layer Y with
  | empty => inl (inl (inl tt))
  | equation x y => inl (inl (inr (x,y)))
  | beside l r => inl (inr (l,r))
  | fresh b => inr b
  end.
Definition rebuild {X : Set} (v : layer X) : graph@{Set Set Set Set} L X :=
  match v with
  | inl (inl (inl _)) => empty
  | inl (inl (inr (x,y))) => equation x y
  | inl (inr (l,r)) => beside l r
  | inr b => fresh b
  end.
Lemma rebuild_view {X : Set} (g : graph@{Set Set Set Set} L X) : rebuild (view g) = g.
Proof. destruct g; reflexivity. Qed.
Fixpoint graph_eq {X : Set} (e : equality X) (g h : graph@{Set Set Set Set} L X) {struct g} :
  {g = h} + {g <> h}.
Proof.
  enough (D : {view g = view h} + {view g <> view h}).
  { destruct D as [E|N]; [left; now rewrite <- (rebuild_view g), <- (rebuild_view h), E|right;congruence]. }
  revert e h; destruct g; intros e h; destruct (view h) as [[[[]|[x y]]|[u v]]|b];
    cbn [view]; try (right; discriminate); try (left; reflexivity).
  - destruct (term_eq e l x), (term_eq e r y); [left|right|right|right]; congruence.
  - destruct (@graph_eq _ e g1 u), (@graph_eq _ e g2 v); [left|right|right|right]; congruence.
  - destruct (@graph_eq _ (opt_eq e) g b); [left|right]; congruence.
Defined.

Context (xs : list L) (all : forall x, In x xs)
  (pol : L -> bool) (ar : L -> nat) (T : L -> L -> option (graph@{Set Set Set Set} L nat))
  (public : list L).

(** Only the interface is pinned. An internal state can be merged across
    component boundaries. A row records the *original* opposite label,
    preserving missing rules as well as ordered ports and bound wires. *)
Definition observe x :=
  (pol x, ar x, if in_dec eqL x public then Some x else None).
Definition initial :=
  classify eqL (pair_eq (pair_eq Bool.bool_dec Nat.eq_dec) (opt_eq eqL)) xs observe.
Definition partners b := filter (fun y => negb (Bool.eqb b (pol y))) xs.
Definition edge x y := if pol x then T x y else T y x.
Definition entry x y :=
  match edge x y with Some g => [(y, g)] | None => [] end.
Definition raw_row :=
  let neg := partners true in let pos := partners false in
  fun x => flat_map (entry x) (if pol x then neg else pos).
Definition adjacency := (L -> list (L * graph@{Set Set Set Set} L nat))%type.
(** Cache each sparse row once for all refinement passes. *)
Definition row := memo eqL xs raw_row.
Lemma row_eq x : row x = raw_row x.
Proof. apply memo_eq. Qed.
Definition paint (f : L -> L) (e : L * graph@{Set Set Set Set} L nat) := (fst e, place f (snd e)).
Definition key (r : adjacency) f x := (f x, map (paint f) (r x)).
Definition step (r : adjacency) (f : L -> L) :=
  classify eqL (pair_eq eqL (list_eq_dec (pair_eq eqL (graph_eq Nat.eq_dec)))) xs (key r f).
Definition minimize :=
  refine eqL xs (step row) (S (length xs)) initial.

Lemma starts x : observe (initial x) = observe x.
Proof. apply class_key. Qed.
Lemma pass f x : key row f (step row f x) = key row f x.
Proof. apply class_key. Qed.
Lemma finer f x : f (step row f x) = f x.
Proof. exact (f_equal fst (pass f x)). Qed.
Lemma canonical f x : step row f (step row f x) = step row f x.
Proof. unfold step at 1 3; apply (class_eq eqL _ xs all); apply pass. Qed.

Lemma keeps (P : (L -> L) -> Prop) :
  (forall f, P f -> P (step row f)) -> P initial -> P minimize.
Proof. intros H I; exact (invariant eqL xs (step row) P H _ _ I). Qed.
Lemma idem x : minimize (minimize x) = minimize x.
Proof.
  revert x; apply (keeps (fun f => forall x, f (f x) = f x)).
  - intros f _; apply canonical.
  - intro x; unfold initial; apply (class_eq eqL _ xs all); apply starts.
Qed.
Lemma interface x : observe (minimize x) = observe x.
Proof.
  revert x; apply (keeps (fun f => forall x, observe (f x) = observe x)).
  - intros f H x; rewrite <- (H (step row f x)), finer; apply H.
  - apply starts.
Qed.
Lemma stable x : map (paint minimize) (row x) = map (paint minimize) (row (minimize x)).
Proof.
  assert (E : step row minimize x = step row minimize (minimize x)).
  { apply (fixed eqL xs all (step row) finer canonical (S (length xs)) initial).
    - lia.
    - intro y; unfold initial; apply (class_eq eqL _ xs all); apply starts. }
  pose proof (pass minimize x) as H; rewrite E, pass in H.
  exact (f_equal snd (eq_sym H)).
Qed.

Lemma polar x : pol (minimize x) = pol x.
Proof. exact (f_equal (@fst bool nat) (f_equal fst (interface x))). Qed.
Lemma arity x : ar (minimize x) = ar x.
Proof. exact (f_equal (@snd bool nat) (f_equal fst (interface x))). Qed.
Lemma pinned x : In x public -> minimize x = x.
Proof.
  intro I; pose proof (f_equal snd (interface x)) as E; unfold observe in E; cbn [snd] in E.
  destruct (in_dec eqL x public), (in_dec eqL (minimize x) public); congruence.
Qed.

Definition project (f : L -> L) p n := option_map (place f) (T p n).

Lemma row_lookup f x y g : pol x <> pol y ->
  (In (y,g) (map (paint f) (row x)) <-> option_map (place f) (edge x y) = Some g).
Proof.
  intro N; rewrite row_eq; unfold raw_row.
  replace (if pol x then partners true else partners false) with (partners (pol x))
    by (destruct (pol x); reflexivity).
  split.
  - intro I; apply in_map_iff in I as [[z h] [E I]].
    unfold paint in E; cbn in E; inversion E; subst.
    apply in_flat_map in I as [t [_ I]]; unfold entry in I.
    destruct (edge x t) eqn:R; [|contradiction].
    destruct I as [E'|[]]; inversion E'; subst; now rewrite R.
  -
    destruct (edge x y) as [h|] eqn:R; [|discriminate].
    intro E; inversion E; subst.
    apply in_map_iff; exists (y,h); split; [reflexivity|].
    apply in_flat_map; exists y; split.
    + apply filter_In; split; [apply all|destruct (pol x), (pol y); cbn; congruence].
    + unfold entry; rewrite R; now left.
Qed.

Lemma edge_step x y : pol x <> pol y ->
  option_map (place minimize) (edge x y) =
  option_map (place minimize) (edge (minimize x) y).
Proof.
  intro N; assert (M : pol (minimize x) <> pol y) by now rewrite polar.
  assert (E : forall g, option_map (place minimize) (edge x y) = Some g <->
    option_map (place minimize) (edge (minimize x) y) = Some g).
  { intro g; rewrite <- (@row_lookup _ _ _ _ N), <- (@row_lookup _ _ _ _ M), stable; reflexivity. }
  destruct (option_map _ _), (option_map _ _); [| | |reflexivity];
    first [specialize (E g)|specialize (E g0)]; intuition congruence.
Qed.

(** Uniformity includes undefined pairs. This is stronger than checking
    the right-hand sides of the surviving rules alone. *)
Definition respects f := forall p n, project f (f p) (f n) = project f p n.
Lemma uniform B : rules_well_formed pol ar T B -> respects minimize.
Proof.
  intros WF p n.
  destruct (pol p) eqn:P, (pol n) eqn:N.
  2: { pose proof (@edge_step p n ltac:(congruence)) as Left.
       pose proof (@edge_step n (minimize p) ltac:(rewrite polar; congruence)) as R.
       unfold edge in *; rewrite polar, P in Left; rewrite polar, N in R.
       unfold project; congruence. }
  all: unfold project; destruct (T (minimize p) (minimize n)) eqn:A, (T p n) eqn:D;
    try reflexivity; first [apply WF in A as [U [V _]]; rewrite polar in U,V; congruence
                           |apply WF in D as [U [V _]]; congruence].
Qed.

Lemma place_ext {D X : Set} (i j : L -> D) (E : forall x, i x = j x) (g : graph L X) :
  place i g = place j g.
Proof.
  assert (R : forall (Y : Set) (t : term L Y), rename i t = rename j t).
  { intros Y t; induction t using terms; cbn; [reflexivity|].
    rewrite E; f_equal; induction H; cbn; congruence. }
  induction g; cbn; congruence.
Qed.

(** A competitor may choose different representatives. The comparison
    is about which labels can share a representative, for the full table
    with the interface fixed and syntactically identical projected graphs. *)
Section Optimal.
Variable q : L -> L.
Hypotheses (Q : forall x, q (q x) = q x) (O : forall x, observe (q x) = observe x)
  (R : respects q).
Lemma projected f (F : forall x, f (q x) = f x) p n :
  project f p n = option_map (place f) (project q p n).
Proof.
  unfold project; destruct (T p n); cbn [option_map]; [|reflexivity].
  rewrite place_twice; f_equal; symmetry; apply place_ext, F.
Qed.
Lemma same_row f (F : forall x, f (q x) = f x) x :
  map (paint f) (row (q x)) = map (paint f) (row x).
Proof.
  assert (P : pol (q x) = pol x) by exact (f_equal (@fst bool nat) (f_equal fst (O x))).
  rewrite !row_eq; unfold raw_row; rewrite P.
  generalize (if pol x then partners true else partners false) as ys.
  intro ys; induction ys as [|y ys IH]; [reflexivity|].
  cbn [flat_map]; rewrite !map_app, IH; f_equal.
  assert (E : option_map (place f) (edge (q x) y) = option_map (place f) (edge x y)).
  { unfold edge; rewrite P; destruct (pol x); fold (project f (q x) y) (project f x y)
      (project f y (q x)) (project f y x).
    - rewrite !(@projected f F); now rewrite <- (R (q x) y), Q, R.
    - rewrite !(@projected f F); now rewrite <- (R y (q x)), Q, R. }
  unfold entry; destruct (edge (q x) y), (edge x y); cbn [option_map] in E; try discriminate;
    cbn [map]; [unfold paint; cbn [fst snd]; injection E as H; now rewrite H|reflexivity].
Qed.
Theorem coarsest x : minimize (q x) = minimize x.
Proof.
  revert x; apply (keeps (fun f => forall x, f (q x) = f x)).
  - intros f F x; unfold step; apply (class_eq eqL _ xs all).
    unfold key; rewrite F, (same_row f F); reflexivity.
  - intro x; unfold initial; apply (class_eq eqL _ xs all), O.
Qed.
End Optimal.
End Minimize.
Print Assumptions uniform.
Print Assumptions coarsest.
