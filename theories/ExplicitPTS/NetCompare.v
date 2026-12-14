From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd.
From PTSrk.ExplicitPTS Require Routing.
From Equations Require Import Equations.
Import ListNotations.

Definition operand bs payload := Cell (stream bs) payload.
Definition ordered (gt:bool) (x y:tree) :=
  if gt then [Leaf y;Leaf x] else [Leaf x;Leaf y].
Lemma reverse_r gt bs : forall acc x p q, completes (Active (ReverseR gt) (stream bs)
  [stream acc;x;p;q]) (S (length bs)) (S (length bs))
  (ordered gt (Cell x p) (operand (rev bs++acc) q)).
Proof.
  induction bs as [|b bs IH]; intros acc x p q.
  - destruct gt. all: eapply next; [reflexivity|apply passive].
  - cbn [length rev]; rewrite <-app_assoc; cbn [app].
    eapply next; [reflexivity|exact (IH (b::acc) x p q)].
Qed.
Lemma reverse_l gt bs : forall acc ys p q, completes (Active (ReverseL gt) (stream bs)
  [stream acc;stream ys;p;q]) (S (length bs)+S (length ys)) (S (length bs)+S (length ys))
  (ordered gt (operand (rev bs++acc) p) (operand (rev ys) q)).
Proof.
  induction bs as [|b bs IH]; intros acc ys p q.
  - eapply next; [reflexivity|]. pose proof (reverse_r gt ys [] (stream acc) p q) as H.
    now rewrite app_nil_r in H.
  - cbn [length rev];rewrite <-app_assoc; cbn [app].
    eapply next; [reflexivity|exact (IH (b::acc) ys p q)].
Qed.

Definition prefer_gt x y gt := if x=?y then gt else y<?x.
Lemma next_gt a b x y gt :
  prefer_gt (Nat.b2n a+2*x) (Nat.b2n b+2*y) gt = prefer_gt x y (update_gt gt a b).
Proof.
  destruct a,b,gt; unfold prefer_gt,update_gt; cbn [Nat.b2n Bool.eqb];
    repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
    repeat match goal with H:(_=?_)=true |- _ => apply Nat.eqb_eq in H
                         | H:(_=?_)=false |- _ => apply Nat.eqb_neq in H end;
    try reflexivity; try lia; apply Bool.eq_true_iff_eq; repeat rewrite Nat.ltb_lt;lia.
Qed.
Lemma drain_r ys : forall gt xl yr p q, exists v,
  completes (Active (DrainR gt) (stream ys) [stream xl;stream yr;p;q]) v v
    (ordered (prefer_gt 0 (number ys) gt)
      (operand (rev xl) p) (operand (rev yr++ys) q)) /\
  v <= length xl+length yr+2*length ys+3.
Proof.
  induction ys as [|b ys IH]; intros gt xl yr p q.
  - rewrite app_nil_r. eexists; split.
    + eapply next; [reflexivity|].
      pose proof (reverse_l gt xl [] yr p q) as H; rewrite app_nil_r in H; exact H.
    + cbn [length];lia.
  - specialize (IH (update_gt gt false b) xl (b::yr) p q); destruct IH as [v [V B]].
    exists (S v); split; [|cbn [length] in *; lia].
    eapply next; [reflexivity|].
    change (prefer_gt 0 (number (b::ys)) gt) with
      (prefer_gt (Nat.b2n false+2*0) (Nat.b2n b+2*number ys) gt).
    rewrite next_gt. cbn [rev] in V; rewrite <-app_assoc in V; exact V.
Qed.
Lemma compare_bits xs : forall ys gt xl yr p q, exists v,
  completes (Active (CompareL gt) (stream xs) [stream ys;stream xl;stream yr;p;q]) v v
    (ordered (prefer_gt (number xs) (number ys) gt)
      (operand (rev xl++xs) p) (operand (rev yr++ys) q)) /\
  v <= length xl+length yr+3*length xs+2*length ys+4.
Proof.
  induction xs as [|a xs IH]; intros ys gt xl yr p q.
  - destruct (drain_r ys gt xl yr p q) as [v [V B]]. exists (S v); split;
      [rewrite app_nil_r;eapply next;[reflexivity|exact V]|cbn;lia].
  - destruct ys as [|b ys].
    + destruct (IH [] (update_gt gt a false) (a::xl) yr p q) as [v [V B]].
      exists (S(S v)); split; [|cbn [length] in *;lia].
      do 2 (eapply next; [reflexivity|]).
      change (prefer_gt (number (a::xs)) (number []) gt) with
        (prefer_gt (Nat.b2n a+2*number xs) (Nat.b2n false+2*0) gt).
      rewrite next_gt. cbn [rev] in V;rewrite <-app_assoc in V; exact V.
    + destruct (IH ys (update_gt gt a b) (a::xl) (b::yr) p q) as [v [V B]].
      exists (S(S v)); split; [|cbn [length] in *;lia].
      do 2 (eapply next; [reflexivity|]).
      cbn [number]; rewrite next_gt. cbn [rev] in V; rewrite <-!app_assoc in V;exact V.
Qed.

Definition by_key {A} (key:A->list bool) (x y:A) := number (key y) <? number (key x).
Definition item {A} (key:A->list bool) (payload:A->tree) x := operand (key x) (payload x).
Inductive layer {A} (key:A->list bool) : forall h, Routing.bank A h -> Routing.bank A h ->
  Routing.bank A h -> Routing.bank A h -> Prop :=
| leaf_layer x y :
    layer key 0 (Routing.lane x) (Routing.lane y)
      (Routing.lane (if by_key key x y then y else x))
      (Routing.lane (if by_key key x y then x else y))
| fork_layer h l r x y a b u v :
    layer key h l x a u -> layer key h r y b v ->
    layer key (S h) (Routing.fork l r) (Routing.fork x y) (Routing.fork a b) (Routing.fork u v).

Lemma compare_one {A} (key:A->list bool) (p:A->tree) x y :
  exists v, completes (Active CompareBanks (Leaf (item key p x)) [Leaf (item key p y)])
    v v [Leaf (item key p (if by_key key x y then y else x));
         Leaf (item key p (if by_key key x y then x else y))] /\
    v<=3*length(key x)+2*length(key y)+8.
Proof.
  destruct (compare_bits (key x) (key y) false [] [] (p x) (p y)) as [v [V B]].
  exists (S (S (S (S v)))); split; [|cbn [length] in B; lia].
  do 4 (eapply next; [reflexivity|]).
  unfold by_key,prefer_gt in *; cbn [rev app] in V.
  destruct (number (key x)=?number (key y)) eqn:E.
  - apply Nat.eqb_eq in E; rewrite E,Nat.ltb_irrefl; exact V.
  - destruct (number (key y)<?number (key x)); exact V.
Qed.

Theorem comparator_layer {A} (key:A->list bool) (p:A->tree) h x y lo hi :
  layer key h x y lo hi -> forall w, (forall a, length(key a)<=w) ->
  exists v, completes (Active CompareBanks (encode (item key p) x) [encode (item key p) y])
    (2*h+5*w+8) v [encode (item key p) lo;encode (item key p) hi] /\
  v+2<=(5*w+10)*2^h.
Proof.
  induction 1; intros w W.
  - destruct (compare_one key p x y) as [v [V B]]. exists v; split.
    + eapply wait; [exact V|cbn [Nat.mul];pose proof (W x);pose proof (W y);lia].
    + cbn [Nat.pow];pose proof (W x);pose proof (W y);lia.
  - destruct (IHlayer1 w W) as [vv [V BV]], (IHlayer2 w W) as [ww [T BT]].
    exists (S (S (vv+ww))); split.
    + replace (2*S h+5*w+8) with (S (S (2*h+5*w+8))) by lia.
      do 2 (eapply next; [reflexivity|]); eapply join_result; [exact V|exact T|reflexivity].
    + rewrite Nat.pow_succ_r';nia.
Qed.
