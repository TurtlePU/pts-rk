From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.

(** [roots] is the preorder directory. A group selects the start addresses
    for one exact subtree key. Tree equality here specifies that key. *)
Fixpoint roots (t : tree) (pos : nat) : list (tree*nat) :=
  (t,pos) :: match t with node _ a b => roots a (S pos) ++ roots b (S pos+size a)
                       | _ => [] end.
Definition matches v (entries : list (tree*nat)) :=
  map (@snd tree nat) (filter (fun e => compare_tree (fst e) (embed v)) entries).
Lemma roots_count t : forall pos, length (roots t pos) = size t.
Proof. induction t; cbn; intros; auto; rewrite length_app, IHt1, IHt2; reflexivity. Qed.

Lemma matches_smaller v t : size t < size v -> forall pos, matches v (roots t pos) = [].
Proof.
  induction t; intros H pos; unfold matches in *; cbn [roots filter map fst];
    match goal with |- context [compare_tree ?u (embed v)] =>
      assert (D: compare_tree u (embed v) = false) by
        (unfold compare_tree; destruct (tree_eq u (embed v)) as [E|]; auto;
         apply (f_equal size) in E; rewrite size_embed in E; lia) end;
    rewrite D; try reflexivity.
  rewrite filter_app,map_app,IHt1,IHt2; auto; cbn [size] in H; lia.
Qed.

(** The transcript connects the directory to the contracted token text.
    Each [None] consumes the whole source occurrence and emits one marker. *)
Definition clean (t : tree) := exists s, t = embed s.
Lemma clean_norm v t : clean (normalize v t) -> normalize v t = t.
Proof.
  assert (W : forall u, clean (wrap v u) -> wrap v u = u /\ clean u).
  { intros u C; unfold wrap in *; destruct (tree_eq u (embed v)); auto.
    destruct C as [[r|i|k|o a b] H]; discriminate. }
  induction t; intros C; cbn [normalize] in *; apply W in C as [-> C]; auto.
  destruct C as [[r|i|k|p a b] E]; try discriminate.
  injection E as _ L R. rewrite IHt1,IHt2; eauto; eexists; eassumption.
Qed.

Lemma normalize_miss v o a b : node o a b <> embed v ->
  normalize v (node o a b) = node o (normalize v a) (normalize v b).
Proof.
  intro N; cbn [normalize]; unfold wrap at 1.
  destruct (tree_eq _ _) as [E|]; auto. exfalso; apply N.
  destruct v as [r|i|k|p l r]; try discriminate.
  injection E as -> L R.
  pose proof (@clean_norm (node p l r) a (ex_intro _ l L)) as A.
  pose proof (@clean_norm (node p l r) b (ex_intro _ r R)) as B.
  cbn [embed]; congruence.
Qed.

Fixpoint layout (v t : tree) : list (option token) :=
  if tree_eq t (embed v) then [None] else
  match t with
  | node o a b => Some (binary_token o) :: layout v a ++ layout v b
  | _ => map (@Some token) (prefix t)
  end.

Definition source_cell v (c : option token) :=
  match c with Some x => [x] | None => prefix (embed v) end.
Definition output_cell (c : option token) :=
  match c with Some x => [x] | None => prefix marker end.

Lemma layout_source v t : flat_map (source_cell v) (layout v t) = prefix t.
Proof.
  induction t; cbn [layout]; destruct (tree_eq _ (embed v)) as [E|N];
    try (rewrite E; cbn; now rewrite app_nil_r); try reflexivity.
  cbn [flat_map source_cell app]; now rewrite flat_map_app, IHt1, IHt2.
Qed.

Lemma layout_output v t : flat_map output_cell (layout v t) = prefix (normalize v t).
Proof.
  induction t; cbn [layout]; destruct (tree_eq _ (embed v)) as [E|N];
    try (rewrite E,normalize_embedded_value; reflexivity);
    try (cbn [normalize]; unfold wrap; destruct (tree_eq _ _); [contradiction|reflexivity]).
  rewrite normalize_miss by exact N; cbn [prefix flat_map output_cell app].
  now rewrite flat_map_app, IHt1, IHt2.
Qed.

Fixpoint offsets v pos (cs : list (option token)) : list nat :=
  match cs with [] => []
  | Some _::rest => offsets v (S pos) rest
  | None::rest => pos::offsets v (pos+size v) rest end.
Lemma offsets_app v cs : forall pos ds, offsets v pos (cs++ds) =
  offsets v pos cs ++ offsets v (pos+length (flat_map (source_cell v) cs)) ds.
Proof.
  induction cs as [|[t|] cs IH]; intros pos ds; cbn [offsets app flat_map source_cell]; auto.
  - now rewrite Nat.add_0_r.
  - rewrite IH; f_equal; f_equal; cbn; lia.
  - rewrite IH; f_equal; f_equal; f_equal; rewrite length_app,prefix_length,size_embed; lia.
Qed.

Theorem group_offsets_exact v t : forall pos, matches v (roots t pos) = offsets v pos (layout v t).
Proof.
  induction t; intro pos; cbn [roots layout]; unfold matches at 1; cbn [filter fst];
    unfold compare_tree at 1; destruct (tree_eq _ (embed v)) as [E|N]; cbn [map offsets]; try reflexivity.
  - rewrite filter_app, map_app.
    change (pos :: matches v (roots t1 (S pos)) ++ matches v (roots t2 (S pos+size t1)) = [pos]).
    apply (f_equal size) in E; rewrite size_embed in E; cbn [size] in E.
    now rewrite !matches_smaller by lia.
  - rewrite filter_app,map_app,offsets_app,layout_source,prefix_length.
    now rewrite <- IHt1, <- IHt2.
Qed.

(** Piece addresses are absolute offsets into the shared literal bank.
    Empty gaps are harmless and keep the count exactly [2*hits+1]. *)
Fixpoint pieces (marker_at width cursor limit : nat) (hits : list nat) : list (nat*nat) :=
  match hits with
  | [] => [(cursor,limit-cursor)]
  | p::rest => (cursor,p-cursor)::(marker_at,1)::pieces marker_at width (p+width) limit rest
  end.
Definition read_piece {A} (bank:list A) (s:nat*nat) :=
  firstn (snd s) (skipn (fst s) bank).
Lemma pieces_count marker_at width hits : forall cursor limit,
  length (pieces marker_at width cursor limit hits) = 2*length hits+1.
Proof. induction hits; cbn; intros; rewrite ?IHhits; lia. Qed.

Lemma take_prefix {A} (xs ys:list A) : firstn (length xs) (xs++ys) = xs.
Proof. rewrite firstn_app, firstn_all, Nat.sub_diag; apply app_nil_r. Qed.

Lemma pieces_layout v bank marker_at :
  read_piece bank (marker_at,1) = prefix marker ->
  forall cs cursor (gap tail:list token),
    skipn cursor bank = gap ++ flat_map (source_cell v) cs ++ tail ->
    flat_map (read_piece bank)
      (pieces marker_at (size v) cursor
        (cursor+length gap+length (flat_map (source_cell v) cs))
        (offsets v (cursor+length gap) cs)) =
      gap ++ flat_map output_cell cs.
Proof.
  intro Mark. induction cs as [|[x|] cs IH]; intros i gap tail E.
  - cbn [offsets pieces flat_map length app] in *.
    rewrite app_nil_r,app_nil_r. unfold read_piece; cbn [fst snd].
    replace (i+length gap+0-i) with (length gap) by lia. rewrite E. apply take_prefix.
  - cbn [offsets flat_map source_cell output_cell app] in *.
    specialize (IH i (gap++[x]) tail).
    rewrite length_app in IH. cbn [length] in IH.
    replace (i+(length gap+1)) with (S (i+length gap)) in IH by lia.
    replace (i+length gap+length (x::flat_map (source_cell v) cs))
      with (S(i+length gap)+length (flat_map (source_cell v) cs)) by (cbn;lia).
    rewrite IH, <-app_assoc; [reflexivity|now rewrite <-app_assoc].
  - cbn [offsets pieces flat_map source_cell output_cell]; rewrite Mark.
    assert (G:read_piece bank (i,i+length gap-i)=gap).
    { unfold read_piece; cbn. replace (i+length gap-i) with (length gap) by lia.
      rewrite E; apply take_prefix. }
    rewrite G. f_equal. f_equal.
    replace (i+length gap+size v) with (i+length gap+size v+length (@nil token)) at 2 by (cbn;lia).
    rewrite length_app,prefix_length,size_embed.
    replace (i+length gap+(size v+length (flat_map (source_cell v) cs)))
      with (i+length gap+size v+length (@nil token)+length (flat_map (source_cell v) cs)) by (cbn;lia).
    apply (IH (i+length gap+size v) [] tail).
    replace (i+length gap+size v) with (size v+(length gap+i)) by lia.
    rewrite <- !skipn_skipn, E.
    cbn [flat_map source_cell]. rewrite skipn_app,skipn_all,Nat.sub_diag; cbn [skipn app].
    rewrite <- (size_embed v), <-prefix_length, <-app_assoc.
    rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity.
Qed.

Theorem occurrence_pieces_exact v t bank pos marker_at tail :
  skipn pos bank = prefix t ++ tail -> read_piece bank (marker_at,1) = prefix marker ->
  flat_map (read_piece bank)
    (pieces marker_at (size v) pos (pos+size t) (matches v (roots t pos))) =
  prefix (normalize v t).
Proof.
  intros Input Mark. rewrite group_offsets_exact, <-layout_output.
  pose proof (@pieces_layout v bank marker_at Mark (layout v t) pos [] tail) as E.
  cbn [length app] in E; rewrite Nat.add_0_r,layout_source,prefix_length in E.
  now apply E.
Qed.
Print Assumptions group_offsets_exact.
Print Assumptions pieces_count.
Print Assumptions occurrence_pieces_exact.
