From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Arith.Wf_nat List Bool Lia Sorting.Permutation.
From Equations Require Import Equations.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
Import ListNotations.

Fixpoint tabulate {A} h : (nat->A) -> bank A h := match h with
  | 0 => fun f => lane (f 0)
  | S k => fun f => fork (tabulate k f) (tabulate k (fun i => f (i+2^k))) end.
Lemma tabulate_read {A} h (f : nat->A) : forall i, i<2^h -> read (tabulate h f) i = f i.
Proof.
  revert f; induction h; intros f i I; [cbn [Nat.pow] in I; replace i with 0 by lia; reflexivity|].
  cbn [tabulate read]; destruct (Nat.ltb_spec0 i (2^h)); [apply IHh;auto|].
  rewrite IHh by (rewrite Nat.pow_succ_r' in I;lia); f_equal;lia.
Qed.
Lemma flat_length {A h} (t : bank A h) : length (flatten t)=2^h.
Proof. induction t; cbn [flatten]; [reflexivity|rewrite length_app, IHt1,IHt2,Nat.pow_succ_r';lia]. Qed.
Lemma member_address {A h} (t : bank A h) x : In x (flatten t) <-> exists i, i<2^h /\ read t i=x.
Proof.
  induction t; cbn [flatten]; [split; [intros [->|[]]; exists 0;auto|intros [i [I <-]];simpl;auto]|].
  rewrite in_app_iff,IHt1,IHt2; split.
  - intros [[i [I U]]|[i [I U]]].
    + exists i; split; [rewrite Nat.pow_succ_r';lia|rewrite read_l;auto].
    + exists (i+2^h); split; [rewrite Nat.pow_succ_r';lia|rewrite read_r;auto].
  - intros [i [I <-]]; destruct (lt_dec i (2^h)).
    + left; exists i; rewrite read_l;auto.
    + right; exists (i-2^h); split; [rewrite Nat.pow_succ_r' in I;lia|].
      replace i with ((i-2^h)+2^h) at 2 by lia; rewrite read_r;reflexivity.
Qed.
Lemma sort_members {A h} key (t : bank A h) x :
  (exists i, i<2^h /\ read (sort h key true t) i=x) <-> exists i, i<2^h /\ read t i=x.
Proof.
  rewrite <- !member_address; pose proof (sort_permutation h key true t) as P; split; apply Permutation_in; auto using Permutation_sym.
Qed.

Inductive message := memory (address value : nat) | request (requester address : nat).
Definition key m := match m with memory a _ => 2*a | request _ a => S (2*a) end.
Definition home n m := match m with memory a _ => a | request i _ => n+i end.
Definition puts m := match m with memory a v => Some (a,v) | _ => None end.
Definition newer {A} (x y : option A) := match y with Some _ => y | None => x end.
Fixpoint last_value {A} (a : nat->option A) i := match i with
  | 0 => None | S k => newer (last_value a k) (a k) end.

(** Prefix doubling uses the latest present value in the left and right
    intervals. In a net a value consists of the key and its payload. *)
Fixpoint propagation {A} (f : nat->option A) h i := match h with
  | 0 => f i
  | S k => if 2^k <=? i then newer (propagation f k (i-2^k)) (propagation f k i)
    else propagation f k i end.
Fixpoint segment {A} (f : nat->option A) start len := match len with
  | 0 => None | S k => newer (segment f start k) (f (start+k)) end.
Lemma newer_assoc {A} (a b c : option A) : newer (newer a b) c = newer a (newer b c).
Proof. destruct b,c;reflexivity. Qed.
Lemma segment_split {A} (f : nat->option A) s a b :
  segment f s (a+b) = newer (segment f s a) (segment f (s+a) b).
Proof. induction b; [rewrite Nat.add_0_r;reflexivity|]; rewrite Nat.add_succ_r;cbn [segment];rewrite IHb,newer_assoc,Nat.add_assoc;reflexivity. Qed.
Lemma segment_zero {A} (f : nat->option A) n : segment f 0 n = last_value f n.
Proof. induction n; cbn [segment last_value Nat.add];congruence. Qed.
Lemma propagation_window {A} (f : nat->option A) h : forall i,
  propagation f h i = segment f (S i-2^h) (Nat.min (S i) (2^h)).
Proof.
  induction h; intro i; [cbn [Nat.pow];replace (S i-1) with i by lia; replace (Nat.min (S i) 1) with 1 by lia;
    cbn [propagation segment];rewrite Nat.add_0_r;destruct (f i);reflexivity|].
  cbn [propagation]; rewrite Nat.pow_succ_r'; set (w:=2^h).
  destruct (Nat.leb_spec w i).
  - rewrite !IHh; fold w.
    replace (Nat.min (S i) w) with w by lia.
    replace (Nat.min (S i) (2*w)) with (Nat.min (S (i-w)) w + w) by lia.
    rewrite segment_split. replace (S(i-w)-w) with (S i-2*w) by lia.
    replace (S i-2*w+Nat.min (S (i-w)) w) with (S i-w) by lia; reflexivity.
  - rewrite IHh;fold w; f_equal; lia.
Qed.
Lemma propagation_exact {A} (f : nat->option A) h i : i<2^h ->
  propagation f h i = last_value f (S i).
Proof. intro I;rewrite propagation_window;replace (S i-2^h) with 0 by lia;rewrite Nat.min_l by lia;apply segment_zero. Qed.

Definition assemble {h} (m q : bank nat h) := fork
  (tabulate h (fun i => memory i (read m i))) (tabulate h (fun i => request i (read q i))).
Definition ordered_messages {h} (m q : bank nat h) := sort (S h) key true (assemble m q).
Lemma original_messages {h} (m q : bank nat h) x :
  (exists i, i<2^(S h) /\ read (ordered_messages m q) i = x) <->
  (exists a, a<2^h /\ x = memory a (read m a)) \/ (exists i, i<2^h /\ x = request i (read q i)).
Proof.
  unfold ordered_messages;rewrite sort_members, <-member_address;cbn [assemble flatten];rewrite in_app_iff,!member_address.
  split; intros [[i [I E]]|[i [I E]]]; [left|right|left|right]; exists i; split;auto;
    rewrite tabulate_read in * by auto || rewrite tabulate_read by auto; congruence.
Qed.
Lemma last_present {A} (f : nat->option A) i x : last_value f i = Some x ->
  exists j, j<i /\ f j=Some x.
Proof. induction i;cbn [last_value];[discriminate|];destruct (f i) eqn:E;cbn [newer].
  - intros H;injection H as <-;exists i;auto.
  - intros H;destruct (IHi H) as [j [? ?]];exists j;intuition lia.
Qed.
Lemma last_since {A} (f : nat->option A) j i x :
  j<=i -> f j=Some x -> (forall k, j<k<=i -> f k=None \/ f k=Some x) -> last_value f (S i) = Some x.
Proof.
  intros L;induction L;intros E K;match goal with |- last_value _ (S ?i) = _ => change (newer (last_value f i) (f i) = Some x) end.
  - rewrite E;reflexivity.
  - destruct (K (S m) ltac:(lia)) as [N|N];rewrite N;[apply IHL;auto;intros;eapply K;lia|reflexivity].
Qed.
Definition reply m carry := match m with
  | memory _ v => Some v
  | request _ a => match carry with Some (b,v) => if a=?b then Some v else None | None => None end end.
Definition replied {h} (m q : bank nat h) :=
  let sorted := ordered_messages m q in tabulate (S h) (fun i =>
    let msg := read sorted i in (home (2^h) msg,reply msg (propagation (fun j => puts (read sorted j)) (S h) i))).
Definition fetch {h} (m : bank nat h) i := if i <? 2^h then Some (read m i) else None.
Theorem multicast {h} (m q : bank nat h) i : i<2^(S h) ->
  let sorted := ordered_messages m q in let msg := read sorted i in
  reply msg (propagation (fun j => puts (read sorted j)) (S h) i) =
  match msg with memory _ v => Some v | request _ a => fetch m a end.
Proof.
  intros I s; rewrite propagation_exact by assumption.
  set (markers := fun j => puts (read s j)).
  assert (T : forall j, j<2^(S h) -> match read s j with
    | memory a v => a<2^h /\ v=read m a | request k a => k<2^h /\ a=read q k end).
  { intros j K; destruct (proj1 (original_messages m q _) (ex_intro _ j (conj K eq_refl)))
      as [[a0 [A E]]|[k [Q E]]]; fold s in E;rewrite E;auto. }
  destruct (read s i) as [a v|k a] eqn:E;[reflexivity|].
  unfold fetch;destruct (Nat.ltb_spec0 a (2^h)) as [A|A].
  - destruct (proj2 (original_messages m q (memory a (read m a))) (or_introl (ex_intro _ a (conj A eq_refl))))
      as [j [J M]];fold s in M.
    pose proof (proj1 (proj2 (bitonic_sort (S h) key true (assemble m q)))) as Ordered;change (forall i j, i<=j -> j<2^S h -> key (read s i)<=key (read s j)) in Ordered.
    assert (JI : j<=i).
    { destruct (le_dec j i);auto;specialize (Ordered i j ltac:(lia) J); rewrite E,M in Ordered;cbn [key] in Ordered;lia. }
    assert (V : last_value markers (S i)=Some (a,read m a)).
    { apply (last_since _ j);auto;[unfold markers;rewrite M;reflexivity|].
      intros u U;pose proof (Ordered j u ltac:(lia) ltac:(lia)) as Low;pose proof (Ordered u i ltac:(lia) I) as High.
      pose proof (T u ltac:(lia)) as Tu;unfold markers;destruct (read s u) as [b w|q0 a0] eqn:Q;[|left;reflexivity].
      rewrite M in Low;rewrite E in High;cbn [key] in Low,High;assert (b=a) by lia;subst;destruct Tu as [_ ->];right;reflexivity. }
    rewrite V;cbn [reply];rewrite Nat.eqb_refl;reflexivity.
  - destruct (last_value markers (S i)) as [[b w]|] eqn:Read;[|reflexivity];apply last_present in Read as [j [J M]].
    specialize (T j ltac:(lia));unfold markers in M;destruct (read s j);cbn [puts] in M;try discriminate.
    injection M as -> ->;cbn [reply];destruct (Nat.eqb_spec a b);intuition lia.
Qed.

Lemma onto_upper n f : (forall i j, i<=j -> j<n -> f i<=f j) ->
  (forall v, v<n -> exists i, i<n /\ f i=v) -> forall i, i<n -> f i<=i.
Proof.
  intros M O i; induction i using lt_wf_ind; intros I; destruct (O i I) as [j [J E]].
  destruct (lt_dec j i); [specialize (H j l J);lia|specialize (M i j ltac:(lia) J);lia].
Qed.
Lemma ordered_onto n f : (forall i j, i<=j -> j<n -> f i<=f j) ->
  (forall v, v<n -> exists i, i<n /\ f i=v) -> (forall i, i<n -> f i<n) ->
  forall i, i<n -> f i=i.
Proof.
  intros M O B i I; pose proof (onto_upper n f M O i I) as U.
  set (mirror := fun j => n-1-f(n-1-j)).
  assert (V : forall j, j<n -> mirror j<=j).
  { apply onto_upper.
    - intros x y X Y; unfold mirror; specialize (M (n-1-y) (n-1-x) ltac:(lia) ltac:(lia));lia.
    - intros v P;destruct (O (n-1-v) ltac:(lia)) as [k [K E]];exists (n-1-k);unfold mirror;
        replace (n-1-(n-1-k)) with k by lia;lia. }
  specialize (V (n-1-i) ltac:(lia));unfold mirror in V;replace (n-1-(n-1-i)) with i in V by lia;specialize (B i I);lia.
Qed.
Definition return_home {A h} (t : bank (nat*A) h) := sort h fst true t.
Lemma routing_by_home {A h} (t : bank (nat*A) h) :
  (forall v, v<2^h -> exists i, i<2^h /\ fst (read t i)=v) ->
  (forall i, i<2^h -> fst (read t i)<2^h) ->
  forall i, i<2^h -> fst (read (return_home t) i)=i.
Proof.
  intros onto bounds; apply ordered_onto.
  - apply (proj1 (proj2 (bitonic_sort h fst true t))).
  - intros v V; destruct (onto v V) as [j [J E]]; pose proof (proj2 (sort_members fst t (read t j)) (ex_intro _ j (conj J eq_refl)))
      as [i [I Q]];exists i;split;auto;unfold return_home;rewrite Q;exact E.
  - intros i I; destruct (proj1 (sort_members fst t _) (ex_intro _ i (conj I eq_refl))) as [j [J P]].
    unfold return_home;rewrite <-P;apply bounds;auto.
Qed.
Definition source_value {h} (m q : bank nat h) id := if id <? 2^h then Some (read m id)
  else fetch m (read q (id-2^h)).
Lemma reply_contents {h} (m q : bank nat h) i : i<2^(S h) ->
  let id := home (2^h) (read (ordered_messages m q) i) in
  read (replied m q) i=(id,source_value m q id) /\ id<2^(S h).
Proof.
  intro I; unfold replied;rewrite tabulate_read by auto;rewrite multicast by auto.
  destruct (proj1 (original_messages m q _) (ex_intro _ i (conj I eq_refl)))
    as [[a [A ->]]|[j [J ->]]];cbn [home];unfold source_value;rewrite Nat.pow_succ_r'.
  - rewrite (proj2 (Nat.ltb_lt _ _) A);split;[reflexivity|lia].
  - destruct (Nat.ltb_spec0 (2^h+j) (2^h));[lia|];replace (2^h+j-2^h) with j by lia;split;[reflexivity|lia].
Qed.
Definition gather {h} (m q : bank nat h) := return_home (replied m q).
Theorem gather_exact {h} (m q : bank nat h) : forall i, i<2^(S h) ->
  read (gather m q) i = (i,source_value m q i).
Proof.
  assert (O : forall v, v<2^S h -> exists j, j<2^S h /\ fst (read (replied m q) j)=v).
  { intros v V; destruct (lt_dec v (2^h)).
    - destruct (proj2 (original_messages m q (memory v (read m v))) (or_introl (ex_intro _ v (conj l eq_refl))))
        as [j [J E]];exists j;split;auto;rewrite (proj1 (reply_contents m q j J)),E;reflexivity.
    - assert (B : v-2^h<2^h) by (rewrite Nat.pow_succ_r' in V;lia).
      destruct (proj2 (original_messages m q _) (or_intror (ex_intro _ (v-2^h) (conj B eq_refl))))
        as [j [J E]];exists j;split;auto;rewrite (proj1 (reply_contents m q j J)),E;cbn [fst home];lia. }
  assert (B : forall i, i<2^S h -> fst (read (replied m q) i)<2^S h).
  { intros j J;destruct (reply_contents m q j J) as [-> P];exact P. }
  intros i I;pose proof (routing_by_home _ O B i I) as K;unfold gather,return_home in *.
  destruct (proj1 (sort_members fst (replied m q) _) (ex_intro _ i (conj I eq_refl))) as [j [J E]].
  rewrite <-E in K |- *;rewrite (proj1 (reply_contents m q j J)) in K |- *;cbn [fst] in K;rewrite K;reflexivity.
Qed.

Lemma injective_onto n f : (forall i, i<n -> f i<n) ->
  (forall i j, i<n -> j<n -> f i=f j -> i=j) ->
  forall v, v<n -> exists i, i<n /\ f i=v.
Proof.
  intros B J;set (xs:=seq 0 n).
  assert (ND : forall ys, incl ys xs -> NoDup ys -> NoDup (map f ys)).
  { intros ys S D; induction D;cbn;[constructor|];constructor.
    - intro P;apply in_map_iff in P as [y [E Y]];apply H;assert (x=y).
      { apply J;[specialize (S x (or_introl eq_refl))|specialize (S y (or_intror Y))|congruence];apply in_seq in S;lia. }
      congruence.
    - apply IHD;intros v V;apply S;right;auto. }
  assert (P : incl (map f xs) xs).
  { intros y Y;apply in_map_iff in Y as [x [<- X]];apply in_seq in X;apply in_seq;specialize (B x ltac:(lia));lia. }
  assert (R : incl xs (map f xs)).
  { apply NoDup_length_incl;[apply ND;[apply incl_refl|apply seq_NoDup]|rewrite length_map;lia|exact P]. }
  intros v V;specialize (R v ltac:(apply in_seq;lia));apply in_map_iff in R as [i [E I]];apply in_seq in I;exists i;auto;lia.
Qed.
(** One lane per exclusive write. Sorting by destination returns the
    value written to each cell, including arbitrary address permutations. *)
Theorem scatter_exact {A h} (writes : bank (nat*A) h) :
  (forall i, i<2^h -> fst (read writes i)<2^h) ->
  (forall i j, i<2^h -> j<2^h -> fst (read writes i)=fst (read writes j) -> i=j) ->
  forall i, i<2^h -> read (return_home writes) (fst (read writes i)) = read writes i.
Proof.
  intros B J i I;pose proof (routing_by_home writes (injective_onto _ _ B J) B _ (B i I)) as K.
  unfold return_home in *;destruct (proj1 (sort_members fst writes _) (ex_intro _ _ (conj (B i I) eq_refl)))
    as [u [U E]];rewrite <-E in K |- *;apply J in K;auto;congruence.
Qed.
