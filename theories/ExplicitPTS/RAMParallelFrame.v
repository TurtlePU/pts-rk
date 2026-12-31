From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing.
Import ListNotations.

(** A lane examines its own header and follows the ends of its (at most
    four) ordered children. All these reads use only the immutable input. *)
Definition header xs k i := match nth_error xs i with
  | Some (Cell (Some t) j) => if kind_eq (fst (layout t)) k then
      if (i <? j) && (j <=? length xs) then Some j else None else None
  | _ => None end.
Fixpoint walk xs ks i := match ks with [] => Some i | k::ks =>
  match header xs k i with Some j => walk xs ks j | None => None end end.
Definition local_ok xs i := match nth_error xs i with
  | Some (Cell (Some t) stop) => match walk xs (snd (layout t)) (S i) with
      | Some j => j =? stop | None => false end
  | _ => false end.
Definition parallel_frame k xs :=
  match header xs k 0 with Some stop => (stop =? length xs) && forallb (local_ok xs) (seq 0 (length xs))
  | _ => false end.

Lemma header_spec xs k i j : header xs k i = Some j <->
  exists t, nth_error xs i = Some (Cell (Some t) j) /\ fst (layout t) = k /\ i < j <= length xs.
Proof.
  split.
  - unfold header; destruct (nth_error xs i) as [[[t|] stop]|] eqn:E; try discriminate.
    destruct (kind_eq (fst (layout t)) k); [|discriminate].
    destruct ((i <? stop) && (stop <=? length xs)) eqn:B; [|discriminate].
    intros H; inversion H; subst. apply andb_true_iff in B as [L U].
    apply Nat.ltb_lt in L; apply Nat.leb_le in U; exists t; auto.
  - intros [t [E [K [L U]]]]; unfold header; rewrite E,K.
    destruct (kind_eq k k); [|congruence]; apply Nat.ltb_lt in L; apply Nat.leb_le in U.
    now rewrite L,U.
Qed.

Lemma cursor_cons {A} (xs : list A) p a r : skipn p xs = a::r ->
  nth_error xs p = Some a /\ skipn (S p) xs = r /\ S p <= length xs.
Proof.
  revert xs; induction p; intros [|x xs] H; simpl in *; try discriminate.
  - inversion H; auto with arith.
  - destruct (IHp xs H) as [E [R B]]; auto with arith.
Qed.

Lemma cursor_read {A} (xs : list A) p a : nth_error xs p = Some a ->
  skipn p xs = a::skipn (S p) xs.
Proof. revert xs; induction p; intros [|x xs] H; simpl in *; try discriminate; [now inversion H|now apply IHp]. Qed.

Definition region xs lo hi := forall i, lo <= i < hi -> local_ok xs i = true.
Lemma serial_info :
 (forall k i src stop tail, parses k i src stop tail -> forall xs,
    i <= length xs -> skipn i xs = src ->
    header xs k i = Some stop /\ i < stop <= length xs /\ skipn stop xs = tail /\ region xs i stop) /\
 (forall ks i src stop tail, parse_children ks i src stop tail -> forall xs,
    i <= length xs -> skipn i xs = src ->
    walk xs ks i = Some stop /\ i <= stop <= length xs /\ skipn stop xs = tail /\ region xs i stop).
Proof.
  apply parse_ind.
  - intros k i t stop src tail K P IH xs B E.
    destruct (cursor_cons _ _ _ _ E) as [N [C J]].
    destruct (IH xs J C) as [W [[M U] [Y R]]].
    split; [apply header_spec; exists t; intuition lia|]; split; [lia|]; split; auto.
    intros j I; destruct (Nat.eq_dec i j) as [<-|D]; [unfold local_ok;rewrite N,W,Nat.eqb_refl;reflexivity|apply R;lia].
  - intros i src xs B E; split; [reflexivity|]; split; [lia|]; split; auto; intros j I;lia.
  - intros k ks i src mid rest stop tail P IH Q J xs B E.
    destruct (IH xs B E) as [H [[L M] [S R]]]; destruct (J xs M S) as [W [K [Y D]]].
    cbn [walk]; rewrite H; split; auto; split; [lia|]; split; auto.
    intros j I; destruct (Nat.lt_ge_cases j mid); [apply R|apply D];lia.
Qed.

Lemma walk_children xs ks : forall first stop,
  (forall j k last, first <= j -> header xs k j = Some last ->
    parses k j (skipn j xs) last (skipn last xs)) ->
  walk xs ks first = Some stop ->
  parse_children ks first (skipn first xs) stop (skipn stop xs).
Proof.
  induction ks; intros p stop IH W; cbn [walk] in W; [inversion W; constructor|].
  destruct (header xs a p) as [j|] eqn:E; [|discriminate].
  eapply parse_cons; [apply IH; [lia|exact E]|].
  apply header_spec in E as [t [_ [_ K]]]; eapply IHks; [|eassumption].
  intros; apply IH; [lia|assumption].
Qed.

Lemma local_serial xs (all : region xs 0 (length xs)) p k stop :
  header xs k p = Some stop -> parses k p (skipn p xs) stop (skipn stop xs).
Proof.
  remember (length xs - p) as fuel eqn:F; revert p F k stop.
  induction fuel as [fuel IH] using lt_wf_ind; intros p F k stop E.
  apply header_spec in E as [t [N [K B]]].
  pose proof (all p ltac:(lia)) as W; unfold local_ok in W; rewrite N in W.
  destruct (walk xs (snd (layout t)) (S p)) as [j|] eqn:G; [|discriminate].
  apply Nat.eqb_eq in W; subst j; rewrite (cursor_read _ _ _ N).
  econstructor; [exact K|]; eapply walk_children; [|exact G].
  intros j k' last J H; eapply IH; [|reflexivity|exact H].
  apply header_spec in H as [u [_ [_ B']]]; lia.
Qed.

Theorem independent_framing k xs : parallel_frame k xs = framed k xs.
Proof.
  apply eq_true_iff_eq; rewrite framing_exact; unfold parallel_frame; split.
  - destruct (header xs k 0) as [j|] eqn:E; [|discriminate].
    intros H; apply andb_true_iff in H as [L A]; apply Nat.eqb_eq in L; subst.
    rewrite forallb_forall in A; assert (R : region xs 0 (length xs)).
    { intros i B; apply A; apply in_seq;lia. }
    exists (length xs); pose proof (local_serial _ R _ _ _ E) as P; now rewrite skipn_all in P.
  - intros [stop P]; destruct serial_info as [C _].
    destruct (C _ _ _ _ _ P xs ltac:(lia) eq_refl) as [E [B [Y W]]].
    assert (stop = length xs).
    { apply (f_equal (@length _)) in Y; rewrite length_skipn in Y; simpl in Y;lia. }
    subst; rewrite E,Nat.eqb_refl; cbn; apply forallb_forall; intros i I; apply W; apply in_seq in I;lia.
Qed.
