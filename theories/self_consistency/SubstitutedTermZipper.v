(** Occurrences commute with original capture-avoiding substitution. The
    returned local environment is obtained by actual binder lifting; no
    annotation is erased, no context equality or type coherence is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes ScopedTermZipper ScopedQueryMoves.

Module SubstitutedTermZipper.
Import NativeProofCodes.NativeProofCodes ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves.

Fixpoint compose {n k} (z : zipper n k) : forall j,zipper k j->zipper n j :=
  match z in zipper m i return forall j,zipper i j->zipper m j with
  | Top=>fun _ q=>q
  | ZPiLeft z B=>fun _ q=>ZPiLeft (compose z _ q) B
  | ZPiRight z A=>fun _ q=>ZPiRight (compose z _ q) A
  | ZLamLeft z b=>fun _ q=>ZLamLeft (compose z _ q) b
  | ZLamRight z A=>fun _ q=>ZLamRight (compose z _ q) A
  | ZAppLeft z u=>fun _ q=>ZAppLeft (compose z _ q) u
  | ZAppRight z f=>fun _ q=>ZAppRight (compose z _ q) f
  end.
Theorem compose_plug n k (z : zipper n k) : forall j q t,
  plug (compose z j q) t=plug q (plug z t).
Proof. induction z;intros j q u;cbn [compose plug];rewrite ?IHz;reflexivity. Qed.
Theorem compose_scope n k (z : zipper n k) : forall j q G,
  scope (compose z j q) G=scope z (scope q G).
Proof. induction z;intros j q G;cbn [compose scope];rewrite ?IHz;reflexivity. Qed.
Theorem compose_address n k (z : zipper n k) : forall j q,
  address (compose z j q)=List.app (address q) (address z).
Proof.
  induction z;intros j q;cbn [compose address];rewrite ?IHz,?app_nil_r,?app_assoc;reflexivity.
Qed.

Inductive mapped (n k : nat) : Type :=
| Mapped {m} : zipper m k -> (Fin n->Term nat m) -> mapped n k.
Arguments Mapped {n k m} _ _.
Fixpoint map_zipper {n k} (z : zipper n k) : forall j,(Fin k->Term nat j)->mapped n j :=
  match z in zipper m i return forall j,(Fin i->Term nat j)->mapped m j with
  | Top=>fun _ s=>Mapped Top s
  | ZPiLeft z B=>fun _ s=>match map_zipper z _ s with
      Mapped q v=>Mapped (ZPiLeft q (replace (transpose v) B)) v end
  | ZPiRight z A=>fun _ s=>match map_zipper z _ s with
      Mapped q v=>Mapped (ZPiRight q (replace v A)) (transpose v) end
  | ZLamLeft z b=>fun _ s=>match map_zipper z _ s with
      Mapped q v=>Mapped (ZLamLeft q (replace (transpose v) b)) v end
  | ZLamRight z A=>fun _ s=>match map_zipper z _ s with
      Mapped q v=>Mapped (ZLamRight q (replace v A)) (transpose v) end
  | ZAppLeft z u=>fun _ s=>match map_zipper z _ s with
      Mapped q v=>Mapped (ZAppLeft q (replace v u)) v end
  | ZAppRight z f=>fun _ s=>match map_zipper z _ s with
      Mapped q v=>Mapped (ZAppRight q (replace v f)) v end
  end.
Definition mapped_root {n k} (r : mapped n k) (t : Term nat n) :=
  match r with Mapped q v=>plug q (replace v t) end.
Definition mapped_address {n k} (r : mapped n k) :=match r with Mapped q _=>address q end.
Definition mapped_focus {n k} (r : mapped n k) (t : Term nat n) : configuration k :=
  match r with Mapped q v=>Focus q (replace v t) end.

Theorem map_plug n k (z : zipper n k) : forall j s t,
  replace s (plug z t)=mapped_root (map_zipper z j s) t.
Proof.
  induction z;intros j s u;cbn [map_zipper plug mapped_root];try reflexivity.
  all: rewrite IHz;destruct (map_zipper z j s);reflexivity.
Qed.
Theorem map_address n k (z : zipper n k) : forall j s,
  mapped_address (map_zipper z j s)=address z.
Proof.
  induction z;intros j s;cbn [map_zipper address mapped_address];try reflexivity.
  all: specialize (IHz j s);destruct (map_zipper z j s);cbn [mapped_address address] in *;congruence.
Qed.
Theorem mapped_focus_root n k (z : zipper n k) j s t :
  root (mapped_focus (map_zipper z j s) t)=replace s (plug z t).
Proof.
  rewrite map_plug;destruct (map_zipper z j s);reflexivity.
Qed.
Theorem mapped_focus_position n k (z : zipper n k) j s t :
  position (mapped_focus (map_zipper z j s) t)=address z.
Proof.
  rewrite <-(map_address _ _ z j s);destruct (map_zipper z j s);reflexivity.
Qed.

Definition embed_focus {k j} (outer : zipper k j) (x : configuration k) : configuration j :=
  match x with Focus z t=>Focus (compose z _ outer) t end.
Theorem embed_root k j (outer : zipper k j) x : root (embed_focus outer x)=plug outer (root x).
Proof. destruct x;apply compose_plug. Qed.

Definition beta_focus {n k j} (outer : zipper k j) (inner : zipper n (S k)) t u :=
  embed_focus outer (mapped_focus (map_zipper inner k (@push nat 0 k u)) t).
Theorem beta_focus_target n k j (outer : zipper k j) (inner : zipper n (S k)) Ann t u :
  step_source (lift_step outer (Contract Ann (plug inner t) u))=
    plug outer (app (lam Ann (plug inner t)) u) /\
  step_target (lift_step outer (Contract Ann (plug inner t) u))=
    root (beta_focus outer inner t u).
Proof.
  rewrite lift_step_source,lift_step_target;split;[reflexivity|].
  unfold beta_focus;rewrite embed_root,mapped_focus_root;reflexivity.
Qed.

End SubstitutedTermZipper.
Print Assumptions SubstitutedTermZipper.map_plug.
Print Assumptions SubstitutedTermZipper.map_address.
Print Assumptions SubstitutedTermZipper.beta_focus_target.
