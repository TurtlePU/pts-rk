From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.PTS Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require Import Paths Projection ClosedTarget Intervals Streaming PairSchedule BlockNames
  PRAMScan PRAMNames PRAMTables PRAMClassifier PRAMInline PRAMInlineProgram.
Import ListNotations.

Definition redex a b v := node app_tag (node lam_tag a b) v.

(** A contraction changes precisely one interval of the original
    preorder stream. The offset includes annotations of lambdas. *)
Record splice (s : tree) p (t : tree) a b v : Prop := {
  selects : subtree s p=Some (redex a b v);
  pieces : exists pre post, length pre=p /\
    Intervals.prefix s=pre++Intervals.prefix (redex a b v)++post /\
    Intervals.prefix t=pre++Intervals.prefix (substitute 0 v b)++post
}.

Lemma splice_left o l r l' p a b v :
  splice l p l' a b v -> splice (node o l r) (S p) (node o l' r) a b v.
Proof.
  intros [Q (pre & post & L & E & F)]; constructor.
  - cbn [subtree]; rewrite (proj2 (Nat.ltb_lt _ _) (subtree_bound _ _ _ Q)); exact Q.
  - exists (binary_token o::pre),(post++Intervals.prefix r); cbn [length Intervals.prefix].
    rewrite E,F,L; split; [reflexivity|]; split; f_equal; now rewrite !app_assoc.
Qed.

Lemma splice_right o l r r' p a b v :
  splice r p r' a b v -> splice (node o l r) (S (size l+p)) (node o l r') a b v.
Proof.
  intros [Q (pre & post & L & E & F)]; constructor.
  - cbn [subtree]; rewrite (proj2 (Nat.ltb_ge (size l+p) (size l)) ltac:(lia)).
    now replace (size l+p-size l) with p by lia.
  - exists (binary_token o::Intervals.prefix l++pre),post; cbn [length Intervals.prefix].
    rewrite E,F,length_app,prefix_length,L; split; [reflexivity|]; split; f_equal; now rewrite !app_assoc.
Qed.

Lemma marked_splice {n} (s t : Term nat n) p :
  marked p s t -> exists a b v, splice (prefix_tree s) p (prefix_tree t) a b v.
Proof.
  induction 1; cbn [prefix_tree].
  - exists (prefix_tree A),(prefix_tree b),(prefix_tree v); rewrite prefix_substitution; constructor.
    + reflexivity.
    + exists [],[]; cbn [length List.app]; now rewrite !app_nil_r.
  - destruct IHmarked as (A&B&V&Q); eauto using splice_left.
  - destruct IHmarked as (A&B&V&Q); rewrite <- prefix_size; eauto using splice_right.
  - destruct IHmarked as (A&B&V&Q); eauto using splice_left.
  - destruct IHmarked as (A&B&V&Q); rewrite <- prefix_size; eauto using splice_right.
  - destruct IHmarked as (A&B&V&Q); eauto using splice_left.
  - destruct IHmarked as (A&B&V&Q); rewrite <- prefix_size; eauto using splice_right.
Qed.

Lemma redex_has_step {n} (s : Term nat n) : forall p a b v,
  subtree (prefix_tree s) p=Some (redex a b v) -> exists t, marked p s t.
Proof.
  induction s as [n i|n x I y J|n i|n x I y J|n x I y J];
    intros [|p] a b v E; cbn [subtree prefix_tree] in E; try discriminate.
  all: try solve [destruct x; cbn [prefix_tree] in E; try discriminate; eexists; constructor].
  all: destruct (Nat.ltb_spec p (size (prefix_tree x))) as [L|R].
  all: try solve [destruct (I _ _ _ _ E) as [z M]; eexists; constructor; exact M].
  all: destruct (J _ _ _ _ E) as [z M]; rewrite prefix_size in R,M;
    replace (S p) with (S (tokens x+(p-tokens x))) by lia; eexists; constructor; exact M.
Qed.

Definition equal_tokens (xs ys : list token) := if list_eq_dec token_eq xs ys then true else false.
Lemma equal_tokens_spec xs ys : equal_tokens xs ys=true <-> xs=ys.
Proof. unfold equal_tokens; destruct (list_eq_dec _ _ _); intuition discriminate. Qed.

(** The two unchanged ranges can use the global four-read table.
    The middle target is a borrowed interval; it need not be separately
    parsed. Its equality is checked by the open-substitution program. *)
Definition splice_test (source target : list token) pos old (body arg : tree) :=
  let suffix := length source - (pos+old) in
  if pos+suffix <=? length target then
    let middle := length target-(pos+suffix) in
    equal_tokens (firstn pos source) (firstn pos target) &&
    generated_eq (annotate 0 arg) (annotate 0 body) (slice target pos middle) &&
    equal_tokens (skipn (pos+old) source) (skipn (pos+middle) target)
  else false.

Lemma three_slices {A} (xs : list A) p m :
  xs=firstn p xs++slice xs p m++skipn (p+m) xs.
Proof.
  unfold slice; rewrite <- (firstn_skipn p xs) at 1; f_equal.
  replace (p+m) with (m+p) by lia; rewrite <- skipn_skipn; symmetry; apply firstn_skipn.
Qed.

Lemma front_read {A} (xs mid post : list A) :
  firstn (length xs) (xs++mid++post)=xs.
Proof. rewrite firstn_app, firstn_all, Nat.sub_diag; simpl; apply app_nil_r. Qed.
Lemma tail_read {A} (xs mid post : list A) :
  skipn (length xs + length mid) (xs++mid++post)=post.
Proof.
  rewrite skipn_app, skipn_all2 by lia; replace (length xs+length mid-length xs) with (length mid) by lia.
  cbn [List.app]; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity.
Qed.

Theorem splice_test_spec src dst p old body arg :
  p+old<=length src ->
  (splice_test src dst p old body arg=true <->
   dst=firstn p src++Intervals.prefix (substitute 0 arg body)++skipn (p+old) src).
Proof.
  intro B; unfold splice_test; set (trail:=length src-(p+old)); set (lead:=firstn p src);
    set (tail:=skipn (p+old) src); set (out:=Intervals.prefix (substitute 0 arg body)).
  assert (L : length lead=p) by (unfold lead; rewrite length_firstn; lia).
  assert (R : length tail=trail) by apply length_skipn.
  destruct (Nat.leb_spec (p+trail) (length dst)) as [OK|NO].
  - set (k:=length dst-(p+trail)); rewrite !andb_true_iff,!equal_tokens_spec, generated_eq_spec.
    2:{ destruct arg; simpl; lia. }
    rewrite substitution_stream; fold out. split.
    + intros [[A C] Z]; rewrite (three_slices dst p k), <- A,<- C,<- Z; reflexivity.
    + intros E; rewrite E; rewrite E in OK.
      assert (K : k=length out) by (unfold k; rewrite E,!length_app; lia).
      rewrite K, <- L; rewrite front_read, offset_slice, tail_read; tauto.
  - split; [discriminate|]; intro E; apply (f_equal (@length _)) in E; rewrite !length_app in E; lia.
Qed.

Definition check_mark s pos (target : tree) :=
  match subtree s pos with
  | Some (node app_tag (node lam_tag a b) v) =>
      splice_test (Intervals.prefix s) (Intervals.prefix target) pos (size (redex a b v)) b v
  | _ => false end.

Lemma splice_agrees s p t a b v : splice s p t a b v ->
  check_mark s p t=true.
Proof.
  intros [Q (pre&post&L&X&Y)]; unfold check_mark; rewrite Q; unfold redex at 1.
  assert (K : p+size (redex a b v)<=length (Intervals.prefix s)) by
    (rewrite X,!length_app,prefix_length; lia).
  apply (splice_test_spec _ _ _ _ _ _ K); rewrite X,<- L, <- (prefix_length (redex a b v)).
  now rewrite front_read,tail_read.
Qed.

Theorem parallel_mark {n} (s t : Term nat n) p :
  check_mark (prefix_tree s) p (prefix_tree t)=true <-> marked p s t.
Proof.
  split.
  - intros E; unfold check_mark in E.
    destruct (subtree (prefix_tree s) p) as [[r|g|idx|o f v]|] eqn:Q; try discriminate.
    destruct o; try discriminate; destruct f as [r|g|idx|o a b]; try discriminate; destruct o; try discriminate.
    destruct (redex_has_step s p a b v Q) as [u M].
    destruct (marked_splice _ _ _ M) as (A & B & V & [S (pre & post & L & X & Y)]).
    rewrite Q in S; injection S as <- <- <-.
    assert (K : p+size (redex a b v)<=length (Intervals.prefix (prefix_tree s))) by
      (rewrite X,!length_app,prefix_length; lia).
    apply (splice_test_spec _ _ _ _ _ _ K) in E; rewrite X,<- L,<- (prefix_length (redex a b v)),
      front_read,tail_read in E.
    assert (t=u) by (apply prefix_injective,prefix_inj; congruence); now subst.
  - intro M; destruct (marked_splice _ _ _ M) as (A&B&V&X); now apply (splice_agrees _ _ _ _ _ _ X).
Qed.
