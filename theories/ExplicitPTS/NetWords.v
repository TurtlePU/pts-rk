From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
Import ListNotations.

(** A polarized fragment of interaction nets.  A state has one principal
    wire facing a positive tree and a fixed number of auxiliary wires,
    followed by the answer port.  Positive trees have their principal
    port at the root.  Hence there is at most one active pair.  The
    word subtrees plugged into a serial cell are completely opaque. *)
Inductive tree :=
| Wire (i : nat)
| Nil | Blank
| Bit (b : bool) (tl : tree)
| Leaf (w : tree)
| Cell (x xs : tree)
| Fork (l r : tree)
| LeftFrame (r k : tree)
| RightFrame (l blank_l k : tree)
| LastFrame (xs : tree).

Inductive head := E | B | Digit (b : bool) | L | C | F | KL | KR | KD.
Definition inspect t :=
  match t with
  | Wire _ => None | Nil => Some (E,[]) | Blank => Some (B,[])
  | Bit b x => Some (Digit b,[x]) | Leaf x => Some (L,[x])
  | Cell x xs => Some (C,[x;xs]) | Fork x y => Some (F,[x;y])
  | LeftFrame y k => Some (KL,[y;k]) | RightFrame x z k => Some (KR,[x;z;k])
  | LastFrame xs => Some (KD,[xs]) end.
Definition arity t :=
  match t with E|B => 0 |Digit _|L|KD => 1 |C|F|KL => 2 |KR => 3 end.

Inductive control := Wrap | Restore | Level | Second | Gather | Odd | Twin | Return.
Definition aux c :=
  match c with Level => 0 |Odd|Return => 2 |_ => 1 end.
Inductive net := Meet (c : control) (principal : tree) (reg : list tree)
               | Answer (out : tree).

(** A wire index names an auxiliary port of the disappearing pair.
    The answer wire is carried by the new control or receives the
    final tree.  Numbers occur only in templates, never as agent labels. *)
Definition rule c h : option net :=
  let a := Wire 0 in let b := Wire 1 in
  let u := Wire 2 in let v := Wire 3 in let z := Wire 4 in
  match c,h with
  | Wrap,C => Some (Meet Wrap b [Cell (Leaf a) u])
  | Wrap,E => Some (Meet Restore a [Nil])
  | Restore,C => Some (Meet Restore b [Cell a u])
  | Restore,E => Some (Meet Level a [])
  | Level,E => Some (Answer (Leaf Blank))
  | Level,C => Some (Meet Second b [a])
  | Second,E => Some (Answer a)
  | Second,C => Some (Meet Gather b [Cell (Fork u a) Nil])
  | Gather,E => Some (Meet Restore a [Nil])
  | Gather,C => Some (Meet Odd b [a;u])
  | Odd,C => Some (Meet Gather b [Cell (Fork u a) v])
  | Odd,E => Some (Meet Twin a [LastFrame b])
  | Twin,L => Some (Meet Return b [Leaf a;Leaf Blank])
  | Twin,F => Some (Meet Twin a [LeftFrame b u])
  | Return,KL => Some (Meet Twin a [RightFrame u v b])
  | Return,KR => Some (Meet Return u [Fork a v;Fork b z])
  | Return,KD => Some (Meet Restore (Cell (Fork b u) a) [Nil])
  | _,_ => None end.

Fixpoint wires t : list nat :=
  match t with Wire i => [i] | Nil|Blank => []
  | Bit _ x|Leaf x|LastFrame x => wires x
  | Cell x y|Fork x y|LeftFrame x y => wires x ++ wires y
  | RightFrame x y k => wires x ++ wires y ++ wires k end.
Fixpoint agents t : nat :=
  match t with Wire _ => 0 | Nil|Blank => 1
  | Bit _ x|Leaf x|LastFrame x => S (agents x)
  | Cell x y|Fork x y|LeftFrame x y => S (agents x + agents y)
  | RightFrame x y k => S (agents x + agents y + agents k) end.
Definition boundary n :=
  match n with Answer t => wires t
  | Meet _ t xs => wires t ++ flat_map wires xs end.
Definition rhs_size n :=
  match n with Answer t => agents t
  | Meet _ t xs => S (agents t + fold_right Nat.add 0 (map agents xs)) end.
Definition well_formed n :=
  match n with Answer _ => True | Meet c _ xs => length xs = aux c end.

Lemma rule_integrity c h n : rule c h = Some n ->
  Permutation (boundary n) (seq 0 (arity h + aux c)) /\
  rhs_size n <= 5 /\ well_formed n.
Proof.
  destruct c,h; cbn; intros H; inversion H; subst; cbn;
  try (split; [apply NoDup_Permutation | split; cbn; lia]);
  try (repeat constructor; simpl; intuition congruence); simpl; intuition congruence.
Qed.

Fixpoint plug env t :=
  match t with Wire i => nth i env Nil | Nil => Nil | Blank => Blank
  | Bit b x => Bit b (plug env x) | Leaf x => Leaf (plug env x)
  | Cell x y => Cell (plug env x) (plug env y)
  | Fork x y => Fork (plug env x) (plug env y)
  | LeftFrame y k => LeftFrame (plug env y) (plug env k)
  | RightFrame x z k => RightFrame (plug env x) (plug env z) (plug env k)
  | LastFrame x => LastFrame (plug env x) end.
Definition reconnect env n :=
  match n with Answer t => Answer (plug env t)
  | Meet c t xs => Meet c (plug env t) (map (plug env) xs) end.
Definition fire n :=
  match n with Answer _ => None
  | Meet c t xs =>
    match inspect t with None => None | Some (h,ch) =>
      if length xs =? aux c then option_map (reconnect (ch ++ xs)) (rule c h)
      else None end end.
Inductive runs : nat -> net -> net -> Prop :=
| still n : runs 0 n n
| contract n p q k : fire n = Some p -> runs k p q -> runs (S k) n q.
Lemma follow i n p : runs i n p -> forall j q, runs j p q -> runs (i+j) n q.
Proof. induction 1; simpl; eauto using contract. Qed.

Fixpoint chain xs :=
  match xs with [] => Nil | x::tl => Cell x (chain tl) end.
Lemma wrap_words xs acc : runs (S (length xs)) (Meet Wrap (chain xs) [chain acc])
  (Meet Restore (chain (rev (map Leaf xs) ++ acc)) [Nil]).
Proof.
  revert acc; induction xs; intros acc; simpl.
  - apply contract with (p:=Meet Restore (chain acc) [Nil]); [reflexivity|constructor].
  - rewrite <-app_assoc; cbn. eapply contract; [reflexivity|exact (IHxs (Leaf a::acc))].
Qed.

Lemma restore_words xs acc : runs (S (length xs)) (Meet Restore (chain xs) [chain acc])
  (Meet Level (chain (rev xs ++ acc)) []).
Proof.
  revert acc; induction xs; intros acc; simpl.
  - eapply contract; [reflexivity|constructor].
  - rewrite <-app_assoc; cbn. eapply contract; [reflexivity|exact (IHxs (a::acc))].
Qed.

Inductive regular : nat -> tree -> Prop :=
| base w : regular 0 (Leaf w)
| node h l r : regular h l -> regular h r -> regular (S h) (Fork l r).

Fixpoint padding t :=
  match t with Fork l r => Fork (padding l) (padding r) | _ => Leaf Blank end.
Lemma twin_tree h t : regular h t -> forall k,
  runs (4*2^h-3) (Meet Twin t [k]) (Meet Return k [t;padding t]).
Proof.
  induction 1 as [w|h l r Hl IHl Hr IHr]; intros k.
  - cbn; eapply contract; [reflexivity|constructor].
  - cbn [padding]. rewrite Nat.pow_succ_r'.
    pose proof (Nat.pow_nonzero 2 h ltac:(lia)).
    replace (4*(2*2^h)-3) with (S ((4*2^h-3) + S ((4*2^h-3)+1))) by lia.
    eapply contract; [reflexivity|]. eapply follow; [apply IHl|].
    eapply contract; [reflexivity|]. eapply follow; [apply IHr|].
    eapply contract; [reflexivity|constructor].
Qed.

Fixpoint pairs xs :=
  match xs with [] => [] | [a] => [Fork a (padding a)]
  | a::b::tl => Fork a b :: pairs tl end.
Lemma pair_ind (P : list tree -> Prop) : P [] -> (forall a, P [a]) ->
  (forall a b tl, P tl -> P (a::b::tl)) -> forall xs, P xs.
Proof.
  intros E0 E1 E2; fix IH 1; intros [|a [|b tl]]; [exact E0|apply E1|apply E2; apply IH].
Qed.

Lemma gather_pass h xs : Forall (regular h) xs -> forall acc,
  exists w, runs w (Meet Gather (chain xs) [chain acc])
    (Meet Restore (chain (rev (pairs xs) ++ acc)) [Nil]) /\
    w <= length xs + 3 + 4*2^h.
Proof.
  induction xs as [|a|a b tl IH] using pair_ind; intros Reg acc.
  - exists 1; split; [eapply contract; [reflexivity|constructor]|simpl; lia].
  - inversion Reg as [|? ? Ra]; subst.
    exists (S (S ((4*2^h-3)+1))); split.
    + do 2 (eapply contract; [reflexivity|]).
      eapply follow; [apply twin_tree; exact Ra|].
      eapply contract; [reflexivity|constructor].
    + cbn [length]; lia.
  - inversion Reg; subst; inversion H2; subst.
    destruct (IH ltac:(assumption) (Fork a b::acc)) as [w [R Bound]].
    exists (S (S w)); split; [|cbn [length]; lia].
    simpl; rewrite <-app_assoc; cbn [app].
    do 2 (eapply contract; [reflexivity|]); exact R.
Qed.

Lemma pairs_length xs :
  length xs <= 2*length (pairs xs) /\ 2*length (pairs xs) <= S (length xs).
Proof. induction xs using pair_ind; cbn; lia. Qed.

Lemma pair_pass h a b tl : Forall (regular h) tl ->
  exists w, runs w (Meet Level (chain (a::b::tl)) [])
    (Meet Level (chain (pairs (a::b::tl))) []) /\
    w <= 2*length (a::b::tl)+6+4*2^h.
Proof.
  intros H; destruct (gather_pass h tl H [Fork a b]) as [w [R Bound]].
  set (ys := rev (pairs tl) ++ [Fork a b]).
  exists (S (S (w + S (length ys)))); split.
  - do 2 (eapply contract; [reflexivity|]). eapply follow; [exact R|].
    pose proof (restore_words ys []) as E1. unfold ys in E1 at 3.
    rewrite app_nil_r, rev_app_distr, rev_involutive in E1. exact E1.
  - unfold ys; rewrite length_app,length_rev.
    pose proof (pairs_length tl); cbn [length]; lia.
Qed.

Fixpoint words t :=
  match t with Leaf x => [x] | Fork x y => words x ++ words y | _ => [] end.
Lemma regular_padding h t : regular h t ->
  regular h (padding t) /\ words (padding t) = repeat Blank (2^h).
Proof.
  induction 1 as [w|h l r L0 [Ll El] R0 [Rr Er]]; cbn; [auto using regular|].
  split; [now constructor|]. rewrite El, Er, <-repeat_app; f_equal; lia.
Qed.

Lemma paired_level h xs : Forall (regular h) xs ->
  Forall (regular (S h)) (pairs xs) /\ exists d,
    flat_map words (pairs xs) = flat_map words xs ++ repeat Blank d.
Proof.
  induction xs as [|a|a b tl IH] using pair_ind; intros R.
  - split; [constructor|exists 0; reflexivity].
  - inversion R as [|? ? Ra]; subst. destruct (regular_padding _ _ Ra) as [P E0].
    split; [repeat constructor; assumption|]. exists (2^h); simpl.
    now rewrite !app_nil_r,E0.
  - inversion R as [|? ? Ra Rab]; subst; inversion Rab as [|? ? Rb Rtl]; subst.
    destruct (IH Rtl) as [Ps [d Ed]]. split.
    + cbn; constructor; auto using regular.
    + exists d; cbn; rewrite Ed, !app_assoc; reflexivity.
Qed.

(** At each level at most one bank is traversed to make its blank
    sibling.  Charging 2^h for that traversal gives a geometric sum,
    independent of the sizes of the individual words. *)
Lemma finish_levels k : forall h xs,
  0 < length xs <= 2^k -> Forall (regular h) xs ->
  exists w hout t d, runs w (Meet Level (chain xs) []) (Answer t) /\
    h <= hout <= h+k /\ regular hout t /\
    words t = flat_map words xs ++ repeat Blank d /\
    w + 10*2^h <= 20*2^k + 10*2^(h+k).
Proof.
  induction k as [|k IH]; intros h [|a [|b tl]] Size Reg;
    try (cbn [length Nat.pow] in Size; lia).
  all: try solve [inversion Reg; subst; exists 2,h,a,0; split;
    [do 2 (eapply contract; [reflexivity|]); constructor |
      cbn [flat_map repeat]; rewrite !app_nil_r; repeat split; try assumption; try lia;
      first [change (2+10*2^h <= 20*1+10*2^(h+0));
              rewrite Nat.add_0_r; lia |
             assert (2^h <= 2^(h+S k)) by (apply Nat.pow_le_mono_r; lia);
             assert (2^(S k) <> 0) by (apply Nat.pow_nonzero; lia); lia]]].
  inversion Reg as [|? ? Ra Rab]; subst; inversion Rab as [|? ? Rb Rt]; subst.
  destruct (pair_pass h a b tl Rt) as [v [V Bv]].
  set (xs:=a::b::tl) in *.
  destruct (paired_level h xs Reg) as [RP [pad EP]].
  pose proof (pairs_length xs) as Sizes. rewrite Nat.pow_succ_r' in Size.
  destruct (IH (S h) (pairs xs) ltac:(lia) RP) as [w [hout [t [d [W [Ht [R [Et Bw]]]]]]]].
  exists (v+w),hout,t,(pad+d). split; [exact (follow _ _ _ V _ _ W)|].
  replace (S h+k) with (h+S k) in * by lia.
  split; [lia|]. split; [exact R|]. split.
  - now rewrite Et,EP,<-app_assoc,repeat_app.
  - rewrite !Nat.pow_succ_r' in *.
    assert (1<=2^k) by (pose proof (Nat.pow_nonzero 2 k ltac:(lia)); lia).
    lia.
Qed.

Lemma regular_length h t : regular h t -> length (words t) = 2^h.
Proof. induction 1; cbn; auto; rewrite length_app; lia. Qed.

Lemma leaf_sequence xs : flat_map words (map Leaf xs) = xs.
Proof. induction xs; cbn; congruence. Qed.

(** No length field or padding count is supplied to the program.  The
    closed input has one list cell per word.  Each positive tree is moved
    by its root wire, so the bound is independent of the word lengths.
    This sequential net contracts one pair per nonterminal round. *)
Theorem serial_word_bank xs :
  exists w t,
    runs w (Meet Wrap (chain xs) [Nil]) (Answer t) /\
    regular (Nat.log2_up (length xs)) t /\
    words t = xs ++ repeat Blank (2^(Nat.log2_up (length xs)) - length xs) /\
    w <= 64*(length xs+1).
Proof.
  destruct xs as [|a tl].
  - exists 3,(Leaf Blank); split.
    + do 3 (eapply contract; [reflexivity|]); constructor.
    + split; [constructor|split; [reflexivity|cbn; lia]].
  - set (xs:=a::tl). set (n:=length xs).
    assert (Pos : 0<n) by (unfold n,xs; cbn; lia).
    set (k:=Nat.log2_up n).
    assert (Cover : n<=2^k) by (apply (proj2 (Nat.log2_up_le_pow2 n k Pos)); lia).
    assert (Small : 2^k <= 2*n).
    { destruct k as [|j] eqn:K; [cbn; lia|].
      assert (j < Nat.log2_up n) by (change (j<k); lia).
      apply (proj2 (Nat.log2_up_lt_pow2 n j Pos)) in H.
      rewrite Nat.pow_succ_r'; lia. }
    assert (Regs : Forall (regular 0) (map Leaf xs)).
    { apply Forall_forall. intros x Hx; apply in_map_iff in Hx as [y [<- _]]; constructor. }
    destruct (finish_levels k 0 (map Leaf xs) ltac:(rewrite length_map; lia) Regs)
      as [w [h [t [d [W [Ht [R [Et Bw]]]]]]]].
    rewrite leaf_sequence in Et. pose proof (regular_length _ _ R) as Card.
    rewrite Et,length_app,repeat_length in Card.
    assert (k<=h) by (apply (proj1 (Nat.log2_up_le_pow2 n h Pos)); unfold n; lia).
    replace h with k in * by lia.
    pose proof (wrap_words xs []) as Wrap0. rewrite app_nil_r in Wrap0.
    pose proof (restore_words (rev (map Leaf xs)) []) as Back.
    rewrite app_nil_r,rev_involutive,length_rev,length_map in Back.
    exists (S n+(S n+w)),t. split.
    + eapply follow; [exact Wrap0|]. eapply follow; [exact Back|exact W].
    + split; [exact R|]. split.
      * change (words t = xs ++ repeat Blank (2^k-length xs)).
        now replace (2^k-length xs) with d by lia.
      * cbn [Nat.add] in Bw; change (S n+(S n+w)<=64*(n+1)); lia.
Qed.
