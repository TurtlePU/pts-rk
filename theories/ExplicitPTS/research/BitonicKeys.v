From Stdlib Require Import Arith.PeanoNat List Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetCompare.
Import ListNotations.

(** The comparator consumes both padded key lists and restores them in order.
    Its payloads are passed through their roots. *)
Definition key_steps (n left_seen right_seen : nat) :=
  4*n + left_seen + right_seen + 4.

Lemma equal_width_bits xs : forall ys gt xl yr p q, length xs = length ys ->
  let k := key_steps (length xs) (length xl) (length yr) in
  completes (Active (CompareL gt) (stream xs) [stream ys;stream xl;stream yr;p;q]) k k
    (ordered (prefer_gt (number xs) (number ys) gt)
      (operand (rev xl++xs) p) (operand (rev yr++ys) q)).
Proof.
  induction xs as [|a xs IH]; intros ys gt xl yr p q E; destruct ys as [|b ys];
    cbn [length] in E; try discriminate; cbv zeta.
  - rewrite !app_nil_r. cbn [length]. unfold key_steps.
    replace (4*0 + length xl + length yr + 4) with
      (S (S (S (length xl)+S (length yr)))) by lia.
    do 2 (eapply next; [reflexivity|]).
    pose proof (reverse_l gt xl [] yr p q) as H; now rewrite app_nil_r in H.
  - specialize (IH ys (update_gt gt a b) (a::xl) (b::yr) p q ltac:(lia)).
    cbv zeta in IH.
    replace (key_steps (length (a::xs)) (length xl) (length yr)) with
      (S(S(key_steps (length xs) (length (a::xl)) (length (b::yr))))) by
      (unfold key_steps; cbn [length]; lia).
    do 2 (eapply next; [reflexivity|]).
    cbn [number]; rewrite next_gt. cbn [rev] in IH; now rewrite <-!app_assoc in IH.
Qed.

Lemma equal_width_leaf {A} (key:A->list bool) (p:A->tree) x y :
  length(key x) = length(key y) ->
  let k := 4*length(key x)+8 in
  completes (Active CompareBanks (Leaf (item key p x)) [Leaf (item key p y)])
    k k [Leaf (item key p (if by_key key x y then y else x));
         Leaf (item key p (if by_key key x y then x else y))].
Proof.
  intros Eq k.
  pose proof (equal_width_bits (key x) (key y) false [] [] (p x) (p y) Eq) as H.
  replace k with (S(S(S(S(key_steps (length(key x)) 0 0))))) by
    (unfold k,key_steps; lia).
  do 4 (eapply next; [reflexivity|]).
  cbv zeta in H. cbn [rev app] in H. unfold by_key,prefer_gt in *.
  destruct (number (key x) =? number (key y)) eqn:E.
  - apply Nat.eqb_eq in E; now rewrite E,Nat.ltb_irrefl.
  - now destruct (number (key y) <? number (key x)).
Qed.

Lemma completed_work_unique r d v out e u other :
  completes r d v out -> completes r e u other -> v=u.
Proof.
  intros A B. destruct (wait _ _ _ _ A (Nat.max d e) (Nat.le_max_l _ _)) as [s [H _]].
  destruct (wait _ _ _ _ B (Nat.max d e) (Nat.le_max_r _ _)) as [t [J _]].
  congruence.
Qed.

Theorem padded_leaf_work {A} (key:A->list bool) (p:A->tree) x y w d v out :
  length(key x)=w -> length(key y)=w ->
  completes (Active CompareBanks (Leaf (item key p x)) [Leaf (item key p y)]) d v out ->
  v=4*w+8.
Proof.
  intros X Y R. rewrite <- X.
  eapply completed_work_unique; [exact R|apply equal_width_leaf; congruence].
Qed.

(** Count work at every paired leaf and the two control interactions at
    every internal binary fork. *)
Theorem padded_layer_work {A} (key:A->list bool) (p:A->tree) h x y lo hi w :
  layer key h x y lo hi -> (forall a,length(key a)=w) ->
  forall d v out, completes (Active CompareBanks (encode (item key p) x)
    [encode (item key p) y]) d v out -> v+2=(4*w+10)*2^h.
Proof.
  intros P W.
  assert (T : exists v, completes (Active CompareBanks (encode (item key p) x)
    [encode (item key p) y]) (2*h+(4*w+8)) v [encode (item key p) lo;encode (item key p) hi]
    /\ v+2=(4*w+10)*2^h).
  { induction P.
    - exists (4*w+8); split; [cbn [encode]; rewrite <- (W x) at 1 2;
        apply equal_width_leaf; now rewrite !W|cbn [Nat.pow]; lia].
    - destruct IHP1 as [vl [V H]], IHP2 as [vr [U G]].
      exists (S(S(vl+vr))); split.
      + replace (2*S h+(4*w+8)) with (S(S(2*h+(4*w+8)))) by lia.
        do 2 (eapply next; [reflexivity|]). eapply join_result; [exact V|exact U|reflexivity].
      + rewrite Nat.pow_succ_r'; nia. }
  destruct T as [z [T E]]. intros d v out R.
  now rewrite (completed_work_unique _ _ _ _ _ _ _ R T).
Qed.

Print Assumptions padded_leaf_work.
Print Assumptions padded_layer_work.
