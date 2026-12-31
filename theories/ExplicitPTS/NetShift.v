From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetExchange PRAMScan.
Import ListNotations.

(** Shift whole blocks along a perfect bank. Each region has two result
    wires and a carry input. At a block the carry input goes straight
    to the shifted output and the original block goes to carry-out.
    A junction connects its left carry-out to its right carry-in and
    joins the two shifted roots with a single passive fork. No inspector
    ever touches the carry wire. *)
Inductive op := Shift | Split | Supply.
Definition aux c := match c with Shift|Split => 1 | Supply => 4 end.
Inductive region := Block (original:tree) | Work (c:op) (focus:tree) (args:list tree)
  | Junction (l r:region).
Definition rule c h :=
  let a:=Wire 0 in let b:=Wire 1 in let u:=Wire 2 in let v:=Wire 3 in let z:=Wire 4 in
  match c,h with
  | Shift,E => Some (Block a)
  | Shift,Digit false => Some (Work Split b [a])
  | Split,F => Some (Work Supply u [a;b;Nil;Nil])
  | Supply,Digit false => Some (Work Supply a [b;u;Bit false v;Bit false z])
  | Supply,E => Some (Junction (Work Shift u [a]) (Work Shift v [b]))
  | _,_ => None end.
Fixpoint boundary r :=
  match r with Block t => wires t | Work _ t xs => wires t++flat_map wires xs
  | Junction x y => boundary x++boundary y end.
Fixpoint size r :=
  match r with Block t => agents t | Work _ t xs => S (agents t+fold_right Nat.add 0 (map agents xs))
  | Junction x y => S (size x+size y) end.
Fixpoint arities r :=
  match r with Work c _ xs => length xs=aux c | Block _ => True
  | Junction l r => arities l /\ arities r end.
Lemma rule_integrity c h r : rule c h=Some r ->
  Permutation (boundary r) (seq 0 (arity h+aux c)) /\ size r<=3 /\ arities r.
Proof.
  destruct c,h; try destruct b; cbn; intros H; inversion H; subst; cbn;
  try (split; [apply NoDup_Permutation | repeat split; cbn; lia]);
  try (repeat constructor; simpl; intuition congruence); simpl; intuition congruence.
Qed.
Fixpoint reconnect env r :=
  match r with Block t => Block (plug env t) | Work c t xs => Work c (plug env t) (map (plug env) xs)
  | Junction l r => Junction (reconnect env l) (reconnect env r) end.
Definition fire c t xs :=
  match inspect t with None => None | Some (h,ch) =>
    if length xs =? aux c then option_map (reconnect (ch++xs)) (rule c h) else None end.
Fixpoint round r :=
  match r with Block _ => (r,0)
  | Work c t xs => match fire c t xs with Some s => (s,1) | None => (r,0) end
  | Junction x y => let '(l,v):=round x in let '(r,w):=round y in (Junction l r,v+w) end.
Fixpoint rounds d r := match d with 0 => (r,0) | S k => let '(s,v):=round r in
  let '(t,w):=rounds k s in (t,v+w) end.
Fixpoint readout r carry :=
  match r with Work _ _ _ => None | Block t => Some (t,carry)
  | Junction x y => match readout x carry with None => None | Some (last,l) =>
    match readout y last with None => None | Some (out,r) => Some (out,Fork l r) end end end.
Lemma round_junction d l r : rounds d (Junction l r) =
  let '(x,v):=rounds d l in let '(y,w):=rounds d r in (Junction x y,v+w).
Proof.
  revert l r; induction d; intros; cbn; auto.
  destruct (round l) as [x v],(round r) as [y w]; rewrite IHd.
  destruct (rounds d x),(rounds d y); f_equal; lia.
Qed.
Lemma step c t xs r d v q : fire c t xs=Some r -> rounds d r=(q,v) ->
  rounds (S d) (Work c t xs)=(q,S v).
Proof. cbn; intros -> ->; reflexivity. Qed.
Lemma supply n : forall a b l r d q v,
  rounds d (Junction (Work Shift (count (n+a)) [l]) (Work Shift (count (n+b)) [r]))=(q,v) ->
  rounds (S n+d) (Work Supply (count n) [l;r;count a;count b])=(q,S n+v).
Proof.
  induction n; intros; cbn [Nat.add count] in *. all: eapply step; [reflexivity|].
  - exact H.
  - specialize (IHn (S a) (S b) l r d q v). rewrite !Nat.add_succ_r in IHn; exact (IHn H).
Qed.
Fixpoint depth j := match j with 0 => 1 | S k => 3+k+depth k end.
Fixpoint work j := match j with 0 => 1 | S k => 3+k+2*work k end.

Theorem shift_blocks d k t : regular (d+k) t ->
  exists q, rounds (depth d) (Work Shift (count d) [t])=(q,work d) /\
  forall seed, regular k seed -> exists last out,
    readout q seed=Some (last,out) /\ regular k last /\ regular (d+k) out /\
    words out ++ words last = words seed ++ words t.
Proof.
  revert t; induction d as [|d IH]; intros t R.
  - exists (Block t); split; [reflexivity|]. intros seed Seed; exists t,seed; auto.
  - cbn [Nat.add] in R; inversion R as [|h l r L T]; subst.
    destruct (IH l L) as [x [X Outl]], (IH r T) as [y [Y Outr]].
    exists (Junction x y); split.
    + cbn [depth work count].
      replace (3+d+2*work d) with (S (S (S d+(work d+work d)))) by lia.
      replace (3+d+depth d) with (S (S (S d+depth d))) by lia.
      do 2 (eapply step; [reflexivity|]).
      change (rounds (S d+depth d) (Work Supply (count d) [l;r;count 0;count 0])=(Junction x y,S d + (work d+work d))).
      apply supply; rewrite Nat.add_0_r, round_junction,X,Y; reflexivity.
    + intros seed Seed. destruct (Outl seed Seed) as [last1 [a [E1 [R1 [Ra Wa]]]]].
      destruct (Outr last1 R1) as [last2 [b [E2 [R2 [Rb Wb]]]]].
      exists last2,(Fork a b); cbn [readout]; rewrite E1,E2; repeat split; auto using regular.
      cbn [Nat.add]; now constructor. cbn [words]; rewrite <-app_assoc,Wb,!app_assoc, Wa; reflexivity.
Qed.

Lemma shift_costs d : depth d <= (d+2)*(d+2) /\ work d+d+4<=5*2^d.
Proof. induction d as [|d [D W]]; cbn; [lia|nia]. Qed.

(** Decoding the shifted bank gives exactly the second memory operand
    of a displacement-scan stage at every in-range lane. *)
Theorem shift_scan_operand d k t (decode:tree->nat) : regular (d+k) t ->
  forall seed, regular k seed -> map decode (words seed)=repeat 0 (2^k) ->
  exists q last out,
    rounds (depth d) (Work Shift (count d) [t])=(q,work d) /\ readout q seed=Some(last,out) /\
    forall i, i<2^(d+k) ->
      nth i (map decode (words out)) 0 =
      if 2^k<=?i then nth (i-2^k) (map decode (words t)) 0 else 0.
Proof.
  intros R seed Seed Z. destruct (shift_blocks d k t R) as [q [Q F]].
  destruct (F seed Seed) as [last [out [O [Rl [Ro Eq]]]]].
  exists q,last,out; split; [exact Q|]. split; [exact O|].
  intros i I; apply (f_equal (map decode)) in Eq; rewrite !map_app,Z in Eq.
  pose proof (regular_length _ _ Ro) as Lo.
  apply (f_equal (fun xs => nth i xs 0)) in Eq. cbn beta in Eq.
  rewrite app_nth1 in Eq by (rewrite length_map;lia). rewrite Eq.
  destruct (2^k<=?i) eqn:B.
  - apply Nat.leb_le in B; rewrite app_nth2 by (rewrite repeat_length;lia).
    now rewrite repeat_length.
  - apply Nat.leb_gt in B; rewrite app_nth1 by (rewrite repeat_length;lia).
    apply nth_repeat.
Qed.
