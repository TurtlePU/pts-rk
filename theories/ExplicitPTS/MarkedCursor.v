From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.PTS Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require Import Paths Checker MarkedCheck Projection ClosedTarget
  Intervals Streaming BorrowedCursor Demands GlobalNames.
Import ListNotations.

(** Weight and original pointer at each node, constructed together in
    postorder. The child weights route an absolute prefix mark in one
    comparison per ancestor. *)
Inductive indexed := leaf (t : tree) | fork (original : tree) (weight : nat) (a b : indexed).
Definition raw t := match t with leaf v | fork v _ _ _ => v end.
Definition weight t := match t with leaf _ => 1 | fork _ w _ _ => w end.
Fixpoint build (t : tree) := match t with node o a b =>
  let x := build a in let y := build b in fork t (S (weight x + weight y)) x y
  | _ => leaf t end.
Lemma build_info t : raw (build t) = t /\ weight (build t) = size t.
Proof. induction t; simpl; intuition congruence. Qed.
Definition test_job j target := compare_jobs [j] target.
Lemma test_job_spec j target : (fst (test_job j target) = true <-> interpretation j = target) /\
  snd (test_job j target) <= size target.
Proof.
  destruct (comparison [j] target) as [E C]; split; auto; rewrite E.
  cbn [contents flat_map]; rewrite app_nil_r; split; [apply prefix_inj|congruence].
Qed.

Definition reject := (false,1).
Definition join_test (side rest : bool * nat) := (fst side && fst rest, S (snd side + snd rest)).
Definition descend_mark (a b : indexed) p x y (go_l go_r : nat -> tree -> bool * nat) :=
  if p <? weight a then join_test (test_job (unshifted (raw b)) y) (go_l p x)
  else join_test (test_job (unshifted (raw a)) x) (go_r (p-weight a) y).

Fixpoint check_mark (s : indexed) (p : nat) (t : tree) : bool * nat :=
  match s with leaf _ => reject | fork head _ a b => match p,head with
  | 0,node app_tag _ _ => match raw a with node lam_tag _ body =>
      test_job (replacing (raw b) 0 body) t | _ => reject end
  | S q,node o _ _ => match t with node o' x y => if op_eq o o' then
      descend_mark a b q x y (check_mark a) (check_mark b) else reject | _ => reject end
  | _,_ => reject end end.
Lemma tree_positive t : 1 <= size t.
Proof. destruct t; simpl; lia. Qed.
Theorem marked_work s : forall p t, snd (check_mark s p t) <= size t.
Proof.
  induction s as [v|v w a IH b J]; intros p t; pose proof (tree_positive t); [exact H|].
  destruct v as [i|i|i|o x y], p as [|p]; cbn [check_mark]; try solve [exact H].
  - destruct o; try exact H; destruct (raw a) as [i|i|i|o u v]; try exact H; destruct o; try exact H; apply test_job_spec.
  - destruct t as [i|i|i|o' u v]; try exact H; destruct (op_eq o o'); [|exact H].
    unfold descend_mark; destruct (p <? weight a); cbn [join_test snd size];
      pose proof (proj2 (test_job_spec (unshifted (raw a)) u));
      pose proof (proj2 (test_job_spec (unshifted (raw b)) v)); specialize (IH p u); specialize (J (p-weight a) v); lia.
Qed.
Lemma cursor_same {n} (s t : Term nat n) :
  fst (test_job (unshifted (prefix_tree s)) (prefix_tree t)) = same s t.
Proof.
  apply Bool.eq_true_iff_eq; rewrite (proj1 (test_job_spec _ _)), same_spec; cbn [interpretation]; split;
    [apply prefix_injective|congruence].
Qed.
Lemma cursor_subst {n} b (a t : Term nat n) :
  fst (test_job (replacing (prefix_tree a) 0 (prefix_tree b)) (prefix_tree t)) = match_subst b a t.
Proof.
  apply Bool.eq_true_iff_eq; rewrite (proj1 (test_job_spec _ _)), match_subst_spec;
    cbn [interpretation]; rewrite <- prefix_substitution; split; [apply prefix_injective|congruence].
Qed.

Theorem marked_exact {n} (s : Term nat n) : forall p t,
  fst (check_mark (build (prefix_tree s)) p (prefix_tree t)) = match_mark s p t.
Proof.
  induction s as [n i|n a IHa b IHb|n i|n a IHa b IHb|n a IHa b IHb]; intros p t;
    cbn [prefix_tree build check_mark match_mark]; try reflexivity; destruct p as [|p]; try reflexivity.
  all: try solve [rewrite (proj1 (build_info _)), (proj1 (build_info _)); destruct a; cbn [project]; try reflexivity; apply cursor_subst].
  all: destruct t; cbn [prefix_tree]; try reflexivity; unfold descend_mark, same_children;
    rewrite (proj2 (build_info _)), prefix_size; cbn [op_eq]; destruct (p <? tokens a);
    unfold join_test; simpl fst; rewrite (proj1 (build_info _)), cursor_same; f_equal; auto.
Qed.

Definition prepared_path := (tree * list (nat * tree))%type.
Definition path_tree {n} (p : path n) : prepared_path :=
  (prefix_tree (start p), map (fun s => (fst s,prefix_tree (snd s))) (arrows p)).
Fixpoint follow (s : tree) (xs : list (nat * tree)) : option tree * nat :=
  match xs with [] => (Some s,1) | (p,t)::rest =>
    let '(ok,k) := check_mark (build s) p t in
    if ok then let '(z,m) := follow t rest in (z,1+size s+k+m)
    else (None,1+size s+k) end.
(** The size contribution counts the visits of build. It can equivalently
    be read from its output root. *)
Definition work_arrows (xs : list (nat * tree)) := fold_right (fun step n => 1+size (snd step)+n) 1 xs.
Lemma follow_work xs : forall s, snd (follow s xs) <= size s + 2 * work_arrows xs.
Proof.
  induction xs as [|[p t] xs IH]; intro s; simpl; [lia|].
  pose proof (marked_work (build s) p t); destruct (check_mark (build s) p t) as [[|] k]; simpl in *; [|lia].
  specialize (IH t); destruct (follow t xs); simpl in *; lia.
Qed.
Lemma follow_exact {n} xs : forall s : Term nat n,
  fst (follow (prefix_tree s) (map (fun q => (fst q, prefix_tree (snd q))) xs)) =
  option_map prefix_tree (checked_end s xs).
Proof.
  induction xs as [|[p t] xs IH]; intro s; [reflexivity|].
  cbn [map follow checked_end fst snd]; pose proof (marked_exact s p t) as E.
  destruct (check_mark (build (prefix_tree s)) p (prefix_tree t)) as [[|] k]; simpl in E; rewrite <- E; [|reflexivity].
  specialize (IH t); destruct (follow _ _); exact IH.
Qed.
Definition check_paths (l r : prepared_path) :=
  let '(x,i) := follow (fst l) (snd l) in let '(y,j) := follow (fst r) (snd r) in
  match x,y with Some a,Some b => let '(ok,k) := test_job (unshifted a) b in (ok,1+i+j+k)
  | _,_ => (false,1+i+j) end.
Lemma check_paths_exact {n} (l r : path n) : fst (check_paths (path_tree l) (path_tree r)) =
  streaming_pair (l,r) (start l) (start r).
Proof.
  unfold check_paths, path_tree, streaming_pair; cbn [fst snd].
  rewrite !(proj2 (same_spec _ _) eq_refl); cbn [andb].
  pose proof (follow_exact (arrows l) (start l)) as L; pose proof (follow_exact (arrows r) (start r)) as R.
  destruct (follow _ _) as [x i]; destruct (follow _ _) as [y j]; simpl in L,R; subst x y.
  destruct (checked_end _ _) as [a|], (checked_end _ _) as [b|]; try reflexivity.
  cbn [option_map]; pose proof (cursor_same a b) as E; destruct (test_job _ _) as [ok k]; exact E.
Qed.

Lemma follow_result_size xs : forall s t, fst (follow s xs) = Some t ->
  size t <= size s + work_arrows xs.
Proof.
  induction xs as [|[p x] xs IH]; intros s t H; simpl in *.
  - injection H as <-; lia.
  - destruct (check_mark (build s) p x) as [[|] k]; try discriminate.
    specialize (IH x t); destruct (follow x xs); simpl in *; specialize (IH H); lia.
Qed.
Definition path_cost (x : prepared_path) := size (fst x) + work_arrows (snd x).
Theorem paths_work l r : snd (check_paths l r) <= 1 + 3 * (path_cost l + path_cost r).
Proof.
  unfold check_paths, path_cost; pose proof (follow_work (snd l) (fst l));
    pose proof (follow_work (snd r) (fst r)); pose proof (follow_result_size (snd r) (fst r)) as S.
  destruct (follow (fst l) (snd l)) as [[x|] i], (follow (fst r) (snd r)) as [[y|] j]; simpl in *; try lia.
  specialize (S y eq_refl); pose proof (proj2 (test_job_spec (unshifted x) y)) as B.
  destruct (test_job _ _) as [ok k]; simpl in *; lia.
Qed.
Lemma path_cost_words {n} (p : path n) : path_cost (path_tree p) <= path_words p.
Proof.
  destruct p as [t xs]; unfold path_cost, path_tree, path_words; simpl; rewrite prefix_size.
  induction xs as [|[i x] xs IH]; simpl; [lia|rewrite prefix_size; lia].
Qed.
Definition checked_pair {n} (p : certificate n) := fst (check_paths (path_tree (fst p)) (path_tree (snd p))).
Lemma checked_pair_exact {n} (p : certificate n) :
  checked_pair p = streaming_pair p (start (fst p)) (start (snd p)).
Proof. destruct p; apply check_paths_exact. Qed.

Lemma named_size {n} (t : Term nat n) : forall f, names_faithful f -> size (project t f) = tokens t.
Proof.
  induction t; cbn [project tokens size]; intros nm F; try reflexivity;
    try solve [rewrite IHt1,IHt2; auto using extend_faithful].
  destruct (proj1 F f) as [[j ->]|[j ->]]; reflexivity.
Qed.
Lemma named_same {n} (a b : Term nat n) f : names_faithful f ->
  fst (test_job (unshifted (project a f)) (project b f)) = same a b.
Proof.
  intro F; apply Bool.eq_true_iff_eq; rewrite (proj1 (test_job_spec _ _)), same_spec; cbn [interpretation];
    split; [apply projected_injective; auto|congruence].
Qed.
Lemma named_beta {n} b (a t : Term nat n) f : names_faithful f ->
  fst (test_job (replacing (project a f) 0 (project b (extend_names f))) (project t f)) = match_subst b a t.
Proof.
  intro F; apply Bool.eq_true_iff_eq; rewrite (proj1 (test_job_spec _ _)), match_subst_spec;
    cbn [interpretation]; rewrite <- substitution_agreement; split; [apply projected_injective;auto|congruence].
Qed.
Theorem named_mark {n} (s : Term nat n) : forall p t f, names_faithful f ->
  fst (check_mark (build (project s f)) p (project t f)) = match_mark s p t.
Proof.
  induction s as [n i|n a IHa b IHb|n i|n a IHa b IHb|n a IHa b IHb]; intros p t f F;
    cbn [project build check_mark match_mark]; try reflexivity.
  all: try solve [destruct (proj1 F i) as [[j ->]|[j ->]]; reflexivity].
  all: destruct p as [|p]; try reflexivity.
  all: try solve [rewrite !(proj1 (build_info _)); destruct a; cbn [project]; try reflexivity;
    first [match goal with F0 : names_faithful ?nm |- context[?nm ?v] => destruct (proj1 F0 v) as [[j ->]|[j ->]]; reflexivity end
          | apply named_beta;auto]].
  all: destruct t; cbn [project]; try reflexivity;
    try solve [match goal with F0 : names_faithful ?nm |- context[?nm ?v] => destruct (proj1 F0 v) as [[j ->]|[j ->]]; reflexivity end].
  all: unfold descend_mark, same_children; rewrite (proj2 (build_info _)), named_size by auto;
    cbn [op_eq]; destruct (p <? tokens a); unfold join_test; simpl fst;
    rewrite (proj1 (build_info _)), named_same by auto using extend_faithful;
    f_equal; auto using extend_faithful.
Qed.

Definition named_path {n} f (p : path n) : prepared_path :=
  (project (start p) f, map (fun s => (fst s, project (snd s) f)) (arrows p)).
Lemma follow_named {n} xs : forall (s : Term nat n) f, names_faithful f ->
  fst (follow (project s f) (map (fun q => (fst q, project (snd q) f)) xs)) =
  option_map (fun t => project t f) (checked_end s xs).
Proof.
  induction xs as [|[p t] xs IH]; intros s f F; [reflexivity|].
  cbn [map follow checked_end fst snd]; pose proof (named_mark s p t f F) as E.
  destruct (check_mark (build (project s f)) p (project t f)) as [[|] k]; simpl in E; rewrite <- E; [|reflexivity].
  specialize (IH t f F); destruct (follow _ _); exact IH.
Qed.
Lemma named_paths {n} f (l r : path n) : names_faithful f ->
  fst (check_paths (named_path f l) (named_path f r)) = checked_pair (l,r).
Proof.
  intro F; rewrite checked_pair_exact; unfold check_paths, named_path, streaming_pair; cbn [fst snd].
  rewrite !(proj2 (same_spec _ _) eq_refl); cbn [andb].
  pose proof (follow_named (arrows l) (start l) f F) as L; pose proof (follow_named (arrows r) (start r) f F) as R.
  destruct (follow _ _) as [x i]; destruct (follow _ _) as [y j]; simpl in L,R; subst x y.
  destruct (checked_end _ _) as [a|], (checked_end _ _) as [b|]; try reflexivity.
  cbn [option_map]; pose proof (named_same a b f F) as E; destruct (test_job _ _) as [ok k]; exact E.
Qed.
Lemma named_path_words {n} (p : path n) f : names_faithful f ->
  path_cost (named_path f p) <= path_words p.
Proof.
  intro F; destruct p as [t xs]; unfold path_cost, named_path, path_words; simpl; rewrite named_size by auto.
  induction xs as [|[i x] xs IH]; simpl; [lia|rewrite named_size by auto; lia].
Qed.
