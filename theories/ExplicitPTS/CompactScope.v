From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Syntax.
From PTSrk.ExplicitPTS Require Import Paths TheoremFile ClosedTarget Projection GlobalNames
  MarkedCursor CompactMachine CompactRefinement.

(** The file namespace consists of stable absolute global addresses and a
    separate zero-based local de Bruijn stack. The image lemmas construct
    the original Fin-indexed syntax in the proof of completeness only. *)
Definition scoped_name g h t := match t with index k => k <? h | symbol j => j <? g | _ => false end.
Fixpoint scoped_tree g h t := match t with rank _ => true | node o a b =>
  scoped_tree g h a && scoped_tree g (under o h) b | _ => scoped_name g h t end.
Definition scoped_path g h (p : prepared_path) := scoped_tree g h (fst p) &&
  forallb (fun q => scoped_tree g h (snd q)) (snd p).
Fixpoint scoped_code g h c := match c with
  | occurrence t => scoped_name g h t | sort_code _ => true
  | product_code a b => scoped_code g h a && scoped_code g (S h) b
  | lambda_code a B b => scoped_code g h a && scoped_tree g (S h) B && scoped_code g (S h) b
  | application_code A B f a => scoped_tree g h A && scoped_tree g (S h) B && scoped_code g h f && scoped_code g h a
  | cast_code t d l r => scoped_code g h t && scoped_code g h d && scoped_path g h l && scoped_path g h r
  | use_code i a => (i <? g) && scoped_code g h a end.
Fixpoint entries F := match F with empty_lib => 0 | next_entry p _ _ => S (entries p) end.
Fixpoint scoped_file F := match F with empty_lib => true | next_entry p c T =>
  scoped_file p && scoped_code (entries p) 0 c && scoped_tree (entries p) 0 T end.

Definition world g h (i : Fin (h+g)) :=
  if number i <? h then index (number i) else symbol (h+g-S (number i)).
Lemma world_extend g h i : world g (S h) i = extend_names (world g h) i.
Proof.
  dependent elimination i as [fzero|fsucc i]; unfold world, extend_names; cbn [number fin_match eq_rect].
  - reflexivity.
  - replace (S (number i) <? S h) with (number i <? h) by reflexivity.
    destruct (number i <? h); simpl; f_equal; lia.
Qed.
Lemma world_zero g i : world g 0 i = @absolute_names g i.
Proof. unfold world; destruct (Nat.ltb_spec0 (number i) 0); [lia|reflexivity]. Qed.
Lemma world_faithful g h : names_faithful (world g h).
Proof.
  split; unfold world.
  - intro i; destruct (number i <? h); eauto.
  - intros i j; destruct (Nat.ltb_spec0 (number i) h), (Nat.ltb_spec0 (number j) h); intro E;
    try discriminate; injection E as E; apply number_injective; pose proof (index_lt i); pose proof (index_lt j); lia.
Qed.
Lemma world_name g h (i : Fin (h+g)) : scoped_name g h (world g h i) = true.
Proof.
  unfold world; pose proof (index_lt i); destruct (Nat.ltb_spec0 (number i) h);
    cbn [scoped_name]; apply Nat.ltb_lt; lia.
Qed.
Lemma number_exists n : forall k, k < n -> exists i : Fin n, number i = k.
Proof.
  induction n; intros [|k] K; try lia; [exists fzero; reflexivity|].
  destruct (IHn k ltac:(lia)) as [j <-]; exists (fsucc j); reflexivity.
Qed.
Lemma absolute_exists g j : j < g -> exists i : Fin g, absolute i = j.
Proof.
  intro H; destruct (number_exists g (g-S j) ltac:(lia)) as [i E]; exists i; unfold absolute; lia.
Qed.
Lemma world_name_image g h t : scoped_name g h t = true <-> exists i, world g h i = t.
Proof.
  split; [|intros [i <-]; apply world_name].
  destruct t as [r|j|k|o a b]; cbn [scoped_name]; try discriminate; rewrite Nat.ltb_lt; intro K.
  - destruct (number_exists (h+g) (h+g-S j) ltac:(lia)) as [i I]; exists i.
    unfold world; rewrite I; destruct (Nat.ltb_spec0 (h+g-S j) h); [lia|f_equal;lia].
  - destruct (number_exists (h+g) k ltac:(lia)) as [i I]; exists i.
    unfold world; rewrite I; destruct (Nat.ltb_spec0 k h); [reflexivity|lia].
Qed.

Lemma scoped_extend {n} g h (f : Fin n -> tree) : (forall i, scoped_name g h (f i) = true) ->
  forall i, scoped_name g (S h) (extend_names f i) = true.
Proof.
  intros K i; dependent elimination i as [fzero|fsucc i]; [reflexivity|].
  specialize (K i); cbn [extend_names fin_match eq_rect]; destruct (f i); try discriminate; simpl in *; auto.
  apply Nat.ltb_lt in K; apply Nat.ltb_lt; lia.
Qed.
Lemma scoped_project {n} (t : Term nat n) : forall g h f, (forall i, scoped_name g h (f i) = true) ->
  scoped_tree g h (project t f) = true.
Proof.
  induction t; intros g h nm K; cbn [project scoped_tree under]; auto.
  all: try solve [specialize (K f); destruct (nm f); try discriminate; exact K].
  all: rewrite andb_true_iff; split; eauto using scoped_extend.
Qed.
Lemma tree_image t : forall g h, scoped_tree g h t = true ->
  exists a : Term nat (h+g), project a (world g h) = t.
Proof.
  induction t as [r|j|k|o a IHa b IHb]; intros g h K.
  - exists (𝓤 r); reflexivity.
  - destruct (proj1 (world_name_image g h (symbol j)) K) as [i E]; exists (var i); exact E.
  - destruct (proj1 (world_name_image g h (index k)) K) as [i E]; exists (var i); exact E.
  - cbn [scoped_tree] in K; apply andb_true_iff in K as [A B].
    destruct (IHa _ _ A) as [x X], (IHb _ _ B) as [y Y].
    destruct o; cbn [under] in *.
    + exists (Π x y); simpl; rewrite X, <- Y; f_equal; apply project_ext; intro i; symmetry; apply world_extend.
    + exists (lam x y); simpl; rewrite X, <- Y; f_equal; apply project_ext; intro i; symmetry; apply world_extend.
    + exists (app x y); simpl; congruence.
Qed.
Lemma named_path_ext {n} (p : path n) f s :
  (forall i, f i = s i) -> named_path f p = named_path s p.
Proof.
  intro E; unfold named_path; f_equal; [apply project_ext;auto|].
  apply map_ext; intros [k t]; simpl; f_equal; apply project_ext;auto.
Qed.
Lemma encode_ext {g n} (c : compact g n) : forall f s, (forall i, f i = s i) -> encode c f = encode c s.
Proof.
  induction c; cbn [encode]; intros nm nm' E; f_equal; eauto using project_ext, named_path_ext;
    first [apply IHc2|apply project_ext]; intro i; dependent elimination i as [fzero|fsucc i];
    cbn [extend_names fin_match eq_rect]; congruence.
Qed.
Lemma path_image g h p : scoped_path g h p = true -> exists x, named_path (world g h) x = p.
Proof.
  destruct p as [t xs]; unfold scoped_path; cbn [fst snd]; rewrite andb_true_iff; intros [T K].
  destruct (tree_image _ _ _ T) as [u U].
  assert (A : exists ys, map (fun s : nat * Term nat (h+g) => (fst s, project (snd s) (world g h))) ys = xs).
  { induction xs as [|[k v] xs IH]; [exists nil; reflexivity|].
    cbn in K; apply andb_true_iff in K as [V K]; destruct (tree_image _ _ _ V) as [w E].
    destruct (IH K) as [ys Y]; exists ((k,w)::ys); cbn; congruence. }
  destruct A as [ys Y]; exists (Path u ys); unfold named_path; cbn; congruence.
Qed.
Lemma path_scoped {n} (p : path n) g h f : (forall i, scoped_name g h (f i) = true) ->
  scoped_path g h (named_path f p) = true.
Proof.
  intro K; unfold scoped_path, named_path; cbn; rewrite scoped_project by assumption; cbn.
  induction (arrows p) as [|[k u] xs IH]; [reflexivity|]; cbn; rewrite scoped_project by assumption; auto.
Qed.

Lemma code_scoped {g n} (c : compact g n) : forall h f,
  (forall i, scoped_name g h (f i) = true) -> scoped_code g h (encode c f) = true.
Proof.
  induction c; cbn [encode scoped_code]; intros h nm K;
    repeat rewrite andb_true_iff; repeat split; eauto using scoped_project, scoped_extend, path_scoped.
  apply Nat.ltb_lt; pose proof (index_lt f); unfold absolute; lia.
Qed.
Lemma code_image c : forall g h, scoped_code g h c = true ->
  exists a : compact g (h+g), encode a (world g h) = c.
Proof.
  induction c as [v|r|a IH b J|a IH B b J|A B f IH a J|t IH d J l r|id a IH]; intros g h H;
    cbn [scoped_code] in H; repeat rewrite andb_true_iff in H.
  - destruct (proj1 (world_name_image _ _ _) H) as [i E]; exists (atom g i); cbn; congruence.
  - exists (sort g r); reflexivity.
  - destruct H as [A B]; destruct (IH _ _ A) as [x X], (J _ _ B) as [y Y].
    exists (pi g x y); cbn; rewrite X,<-Y; f_equal; apply encode_ext; intro i; symmetry; apply world_extend.
  - destruct H as [[A B0] C]; destruct (IH _ _ A) as [x X], (J _ _ C) as [y Y], (tree_image _ _ _ B0) as [z Z].
    exists (lambda g x z y); cbn; rewrite X, <- Y, <- Z; f_equal; first [apply encode_ext|apply project_ext];
      intro i; symmetry; apply world_extend.
  - destruct H as [[[A0 B0] P] Q]; destruct (IH _ _ P) as [x X], (J _ _ Q) as [y Y],
      (tree_image _ _ _ A0) as [u U], (tree_image _ _ _ B0) as [v V].
    exists (apply_term g u v x y); cbn; rewrite X,Y,U, <-V; f_equal; apply project_ext; intro i; symmetry; apply world_extend.
  - destruct H as [[[P Q] L] R]; destruct (IH _ _ P) as [x X], (J _ _ Q) as [y Y],
      (path_image _ _ _ L) as [p P0], (path_image _ _ _ R) as [q Q0].
    exists (convert g x y (p,q)); cbn; congruence.
  - destruct H as [P Q]; apply Nat.ltb_lt in P; destruct (absolute_exists _ _ P) as [i I], (IH _ _ Q) as [x X].
    exists (use_theorem g i x); cbn; congruence.
Qed.
Lemma encoded_entries {g} (F : file g) : entries (encode_file F) = g.
Proof. induction F; simpl; congruence. Qed.
Lemma encoded_scope {g} (F : file g) : scoped_file (encode_file F) = true.
Proof.
  induction F as [|g F IH c T]; [reflexivity|].
  cbn [encode_file scoped_file]; rewrite IH, encoded_entries, andb_true_iff; cbn [andb].
  assert (W : forall i, scoped_name g 0 (@absolute_names g i) = true).
  { intro i; rewrite <- world_zero; apply world_name. }
  split; auto using code_scoped, scoped_project.
Qed.
Theorem file_image f : scoped_file f = true <-> exists F : file (entries f), encode_file F = f.
Proof.
  split; [|intros [F <-]; apply encoded_scope]; induction f as [|p IH c T]; intro H.
  - exists empty_file; reflexivity.
  - cbn [scoped_file] in H; repeat rewrite andb_true_iff in H; destruct H as [[P C] T0].
    destruct (IH P) as [G E], (code_image _ _ _ C) as [a A], (tree_image _ _ _ T0) as [u U].
    exists (entry G a u); cbn [encode_file]; rewrite E; f_equal.
    + rewrite <- A; apply encode_ext; intro i; symmetry; apply world_zero.
    + rewrite <- U; apply project_ext; intro i; symmetry; apply world_zero.
Qed.

(** Carry the number of preceding entries, avoiding a length traversal at
    every declaration. All ordinary fields are validated, including fields
    that a failed type check might otherwise leave unused. *)
Fixpoint scope_pass f := match f with empty_lib => (0,true) | next_entry p c T =>
  let '(g,ok) := scope_pass p in (S g, ok && scoped_code g 0 c && scoped_tree g 0 T) end.
Lemma scope_pass_exact f : scope_pass f = (entries f,scoped_file f).
Proof. induction f; cbn; rewrite ?IHf; reflexivity. Qed.
Definition check f := snd (scope_pass f) && accepted (out (verify f)).
Theorem word_file_check f : check f = true <-> exists g (F : file g), encode_file F = f /\ checked_file F.
Proof.
  unfold check; rewrite scope_pass_exact, andb_true_iff; cbn [snd]; split.
  - intros [S V]; destruct (proj1 (file_image f) S) as [F E]; exists _,F; split; auto.
    apply verify_encoded; now rewrite E.
  - intros [g [F [<- H]]]; split; [apply encoded_scope|now apply verify_encoded].
Qed.
