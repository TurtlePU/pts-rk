From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetCompare NetControl NetPropagate NetBatch.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork BatchMemory.
From Equations Require Import Equations.
Import ListNotations.

Lemma bank_ext {A h} (x:bank A h) : forall y,
  (forall i,i<2^h -> read x i=read y i) -> x=y.
Proof.
  induction x;intros y E.
  - dependent elimination y as [lane b]. f_equal;apply (E 0);cbn;lia.
  - dependent elimination y as [fork a b];rename h0 into h;f_equal.
    + apply IHx1;intros i I;specialize (E i ltac:(rewrite Nat.pow_succ_r';lia));now rewrite !read_l in E by lia.
    + apply IHx2;intros i I;specialize (E (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));now rewrite !read_r in E.
Qed.
Lemma zip_read {A B h} (x:bank A h) : forall (y:bank B h) i,
  read (zip x y) i=(read x i,read y i).
Proof.
  induction x;intros y i;first [dependent elimination y as [lane b]|dependent elimination y as [fork a b]];
  cbn [zip left_bank right_bank datum read]; auto;destruct (_ <? _);auto.
Qed.
Lemma split_map {A B h} (f:A->B) (ka:A->nat) (kb:B->nat) (H:forall x,kb(f x)=ka x)
  (x:bank A h) : forall y,
  split_layer kb (bmap f x) (bmap f y)=
  let '(l,r):=split_layer ka x y in (bmap f l,bmap f r).
Proof.
  induction x;intros y.
  - dependent elimination y as [lane b];cbn [bmap split_layer datum].
    unfold small,large;rewrite !H;destruct (_ <=? _);reflexivity.
  - dependent elimination y as [fork a b];cbn [split_layer left_bank right_bank bmap].
    rewrite IHx1,IHx2;destruct (split_layer ka x1 a),(split_layer ka x2 b);reflexivity.
Qed.
Lemma merge_map {A B} (f:A->B) ka kb (H:forall x,kb(f x)=ka x) h :
  forall dir (x:bank A h), merge h kb dir (bmap f x)=bmap f (merge h ka dir x).
Proof.
  induction h; intros dir x; [dependent elimination x;reflexivity|].
  dependent elimination x as [fork l r];cbn [merge bmap left_bank right_bank].
  rewrite (split_map _ _ _ H);destruct (split_layer ka l r);destruct dir; cbn [bmap];now rewrite !IHh.
Qed.
Lemma sort_map {A B} (f:A->B) ka kb (H:forall x,kb(f x)=ka x) h :
  forall dir (x:bank A h), sort h kb dir (bmap f x)=bmap f (sort h ka dir x).
Proof.
  induction h; intros dir x; [dependent elimination x;reflexivity|].
  dependent elimination x as [fork l r];cbn [sort bmap left_bank right_bank];rewrite !IHh.
  exact (merge_map f ka kb H _ dir (fork (sort h0 ka true l) (sort h0 ka false r))).
Qed.
Lemma prop_map {A B} (f:A->B) n : forall a b i, i<2^n ->
  (forall j,j<=i->option_map f (a j)=b j) ->
  option_map f (propagation a n i)=propagation b n i.
Proof.
  intros a b i I H;rewrite !propagation_exact by assumption.
  assert (T:forall k,k<=S i->option_map f (last_value a k)=last_value b k).
  { induction k;intros K;cbn [last_value];auto. rewrite <-H by lia.
    destruct (a k);cbn;auto;apply IHk;lia. }
  apply T;lia.
Qed.

Section Decode.
Context {A:Type} (request:A->bool) (address home value:A->list bool).
Definition message_at n a :=
  if request a then BatchMemory.request (number (home a)-n) (number (address a))
  else memory (number (address a)) (number (value a)).
Definition store_at a := (number (address a),number (value a)).
Definition answer_at (p:A*option A) :=
  (number (home (fst p)),option_map number (NetBatch.answer request address value (fst p) (snd p))).
Lemma record_key n a : BatchMemory.key (message_at n a)=key_value (keybits request address) a.
Proof. unfold message_at,key_value,keybits;destruct (request a);cbn;lia. Qed.
Lemma record_marks n a : option_map store_at (marker request a)=puts (message_at n a).
Proof. unfold message_at,marker,store_at;destruct (request a);reflexivity. Qed.
Lemma record_reply n a c :
  option_map number (NetBatch.answer request address value a c)=
  reply (message_at n a) (option_map store_at c).
Proof.
  unfold NetBatch.answer,message_at;destruct (request a),c;cbn [reply option_map store_at];
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;reflexivity.
Qed.

Theorem packet_refinement h (m q:bank nat h) (t:bank A (S h)) :
  bmap (message_at (2^h)) t=assemble m q ->
  (forall i,i<2^(S h) -> number(home(read t i))=BatchMemory.home (2^h) (message_at (2^h) (read t i))) ->
  bmap answer_at (NetBatch.gather request address home t)=BatchMemory.gather m q.
Proof.
  intros Layout Homes.
  set (ordered:=ordered_bank request address t).
  assert (P:bmap (message_at (2^h)) ordered=ordered_messages m q).
  { unfold ordered,ordered_bank,ordered_messages;rewrite <-Layout; symmetry;apply sort_map;apply record_key. }
  assert (Mem:forall i,i<2^S h->number(home(read ordered i))=BatchMemory.home (2^h) (message_at (2^h) (read ordered i))).
  { intros i I;destruct (proj1 (sort_members (key_value (keybits request address)) t (read ordered i)) (ex_intro _ i (conj I eq_refl))) as [j [J E]].
    specialize (Homes j J);now rewrite <-E. }
  unfold NetBatch.gather,BatchMemory.gather,return_home.
  rewrite <- (sort_map answer_at _ fst (fun _=>eq_refl)).
  f_equal. apply bank_ext;intros i I;rewrite bmap_read.
  unfold reply_bank_values;rewrite zip_read. unfold carriers;fold ordered.
  unfold replied;rewrite tabulate_read by assumption. unfold answer_at; cbn [fst snd].
  rewrite (Mem i I),(record_reply (2^h)),newest_at_lane by assumption.
  assert (Orig:message_at (2^h) (read ordered i)=read (ordered_messages m q) i).
  { rewrite <-P,bmap_read;reflexivity. }
  rewrite Orig; f_equal; f_equal.
  apply prop_map;[assumption|]. intros j J;rewrite bmap_read,(record_marks (2^h)),<-P,bmap_read;reflexivity.
Qed.
End Decode.
