From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMClassifier PRAMMarks.
Import ListNotations.

Fixpoint nodes t :=
  match t with node o a b => t::nodes a++nodes b | _=>[t] end.
Lemma nodes_length t : length (nodes t)=size t.
Proof. induction t; cbn [nodes length size]; now rewrite ?length_app,?IHt1,?IHt2. Qed.

Lemma nodes_at t : forall p,
  match subtree t p with None=>length (nodes t)<=p
  | Some u=>exists pre post, nodes t=pre++nodes u++post /\ length pre=p end.
Proof.
  induction t as [r|g|idx|o a IH b J]; intros [|p]; cbn [subtree];
    try (exists [],[]; cbn [app]; now rewrite app_nil_r); try (simpl; lia).
  destruct (Nat.ltb_spec p (size a)) as [L|R].
  - specialize (IH p); destruct (subtree a p) as [v|].
    + destruct IH as (x&y&E&X); exists (node o a b::x),(y++nodes b); cbn [nodes length].
      rewrite E,X; split; auto; f_equal; now rewrite !app_assoc.
    + rewrite nodes_length in IH; lia.
  - specialize (J (p-size a)); destruct (subtree b (p-size a)) as [v|].
    + destruct J as (x&y&E&X); exists (node o a b::nodes a++x),y; cbn [nodes length].
      rewrite E,length_app,nodes_length; split; [f_equal; now rewrite !app_assoc|lia].
    + cbn [nodes length]; rewrite length_app,nodes_length; lia.
Qed.

Definition kind x :=
  match x with node app_tag _ _=>1 | node lam_tag _ _=>2 | _=>0 end.
Definition kinds t:=map kind (nodes t).
Definition lengths t:=map size (nodes t).
Definition read_length (lens : list nat) i:=nth i lens 0.

Record redex_address := Address { redex_length:nat; body_begin:nat; body_size:nat; arg_begin:nat; arg_size:nat }.
Definition indexed_mark (tags lens : list nat) p :=
  if (nth p tags 0 =? 1) && (nth (S p) tags 0 =? 2) then
    let body := S (S p)+read_length lens (S (S p)) in
    let arg := S p+read_length lens (S p) in
    Some (Address (read_length lens p) body (read_length lens body) arg (read_length lens arg))
  else None.

Lemma root_at (f : tree -> nat) t d : nth 0 (map f (nodes t)) d=f t.
Proof. destruct t; reflexivity. Qed.

Lemma field_offset (f : tree->nat) s p t i :
  subtree s p=Some t -> i<size t ->
  nth (p+i) (map f (nodes s)) 0 = nth i (map f (nodes t)) 0.
Proof.
  intros S I; pose proof (nodes_at s p) as A; rewrite S in A.
  destruct A as (pre&post&E&L); rewrite E,!map_app, <- L, <- (length_map f pre) at 1.
  apply PRAMClosed.interval_read; rewrite length_map,nodes_length; assumption.
Qed.

Lemma field_head f s p t : subtree s p=Some t -> nth p (map f (nodes s)) 0=f t.
Proof.
  intro S; replace p with (p+0) at 1 by lia; rewrite (field_offset f s p t 0 S) by (destruct t; simpl; lia).
  apply root_at.
Qed.

Lemma first_child s p o a b : subtree s p=Some (node o a b) ->
  forall f, nth (S p) (map f (nodes s)) 0=f a.
Proof.
  intros Q f; replace (S p) with (p+1) by lia; rewrite (field_offset f s p (node o a b) 1 Q)
    by (destruct a; simpl; lia).
  cbn [nodes map nth]; rewrite map_app, app_nth1 by (rewrite length_map,nodes_length; destruct a; simpl; lia).
  apply root_at.
Qed.

Lemma read_redex f s p a b v :
  subtree s p=Some (redex a b v) ->
  nth (p+2) (map f (nodes s)) 0=f a /\
  nth (p+(2+size a)) (map f (nodes s)) 0=f b /\
  nth (p+(2+size a+size b)) (map f (nodes s)) 0=f v.
Proof.
  intro Q; assert (V:0<size v) by (destruct v; simpl; lia).
  assert (B:0<size b) by (destruct b; simpl; lia).
  assert (A:0<size a) by (destruct a; simpl; lia).
  rewrite !(field_offset f s p (redex a b v) _ Q) by (cbn [size redex]; lia).
  cbn [redex nodes map]; rewrite !map_app.
  set (xs:=map f (nodes a)); set (ys:=map f (nodes b)); set (zs:=map f (nodes v)).
  assert (LX:length xs=size a) by (unfold xs; rewrite length_map,nodes_length; auto).
  assert (LY:length ys=size b) by (unfold ys; rewrite length_map,nodes_length; auto).
  cbn [app nth]; rewrite <- LX,<- LY.
  cbn [map app nth]; rewrite ?map_app, ?(eq_sym (app_assoc _ _ _)).
  replace (2+length xs+length ys) with (S (S (length xs+length ys))) by lia.
  cbn [Nat.add nth]; fold xs ys; split.
  - rewrite app_nth1 by lia; apply root_at.
  - split.
    + rewrite app_nth2 by lia; rewrite Nat.sub_diag,app_nth1 by lia; apply root_at.
    + rewrite app_nth2 by lia; replace (length xs+length ys-length xs) with (length ys) by lia.
      rewrite app_nth2 by lia; rewrite Nat.sub_diag; apply root_at.
Qed.

Theorem indexed_mark_exact s p :
  indexed_mark (kinds s) (lengths s) p =
  match subtree s p with
  | Some (node app_tag (node lam_tag a b) v) =>
    Some (Address (size (redex a b v)) (p+2+size a) (size b)
                (p+2+size a+size b) (size v))
  | _=>None end.
Proof.
  unfold indexed_mark,kinds,lengths,read_length.
  destruct (subtree s p) as [t|] eqn:Q.
  - rewrite (field_head kind _ _ _ Q).
    destruct t as [r|g|i|o f v]; try reflexivity; destruct o; try reflexivity.
    rewrite (first_child _ _ _ _ _ Q kind); destruct f as [r|g|i|o a b]; try reflexivity; destruct o; try reflexivity.
    cbn [kind Nat.eqb andb].
    pose proof (read_redex size _ _ _ _ _ Q) as [A [B V]].
    rewrite (field_head size _ _ _ Q),(first_child _ _ _ _ _ Q size).
    replace (S (S p)) with (p+2) by lia; rewrite A.
    replace (p+2+size a) with (p+(2+size a)) by lia; rewrite B.
    replace (S p+size (node lam_tag a b)) with (p+(2+size a+size b)) by (cbn [size]; lia).
    rewrite V; f_equal; f_equal; cbn [size redex]; lia.
  - pose proof (nodes_at s p) as H; rewrite Q in H; rewrite nth_overflow by (rewrite length_map; assumption); reflexivity.
Qed.
