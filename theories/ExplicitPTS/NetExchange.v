From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords.
Import ListNotations.

(** Nets with one or two output wires.  Frames consist only of positive
    agents attached to child output wires.  They create no active pairs.
    In particular the two outputs of a copier have separate wires. *)
Inductive op := Dup | Zip | ZipL | ZipF | Swap | ExchangeF | DescendF | RepCount
  | Exchange | AtFork | TakeFork | SendCount | Align | AlignL | AlignF
  | Plus (carry:bool) | Await (carry bit:bool) | Increment | AddMap | AddLeaf | AddFork | Erase | ZeroTree | ZeroCount
  | CompareBanks | OtherLeaf | OtherFork | RecordL | RecordR
  | CompareL (gt:bool) | CompareR (gt bit:bool) | DrainR (gt:bool)
  | ReverseL (gt:bool) | ReverseR (gt:bool).
Definition inports c :=
  match c with Dup|ExchangeF => 0 | Zip|ZipL|Swap|DescendF => 1
  | ZipF|AlignF => 2 | RepCount|SendCount => 4
  | AtFork|Increment|Erase|ZeroTree => 0 | Exchange|TakeFork|Align|AlignL|Plus _|Await _ _|AddMap|AddLeaf => 1
  | AddFork|ZeroCount|OtherFork|RecordR => 2
  | CompareBanks|OtherLeaf|RecordL => 1
  | CompareL _|CompareR _ _ => 5 | DrainR _|ReverseL _|ReverseR _ => 4 end.
Inductive unary := Bits (b:bool) | Leaves | Siblings | DigitOut (b:bool) | LeafOut.
Inductive binary := Fork1 | Fork2 | Cell2 | Partners | EmptyPair | Stash | DiscardLeft.
Inductive region :=
| Passive (roots : list tree)
| Active (c : op) (port : tree) (xs : list tree)
| Above (u : unary) (x : region)
| Across (b : binary) (l r : region).

(** The unary depth is low-information data: a chain of zero bits.  At
    a recursive swap, one inspector duplicates the entire remaining
    count into two accumulators before connecting the child controls. *)
Definition update_gt (gt a b:bool) := if Bool.eqb a b then gt else a.
Definition local c h : option region :=
  let a := Wire 0 in let b := Wire 1 in let u := Wire 2 in
  let v := Wire 3 in let z := Wire 4 in let x := Wire 5 in
  match c,h with
  | Dup,E => Some (Passive [Nil;Nil])
  | Dup,B => Some (Passive [Blank;Blank])
  | Dup,Digit bit => Some (Above (Bits bit) (Active Dup a []))
  | Dup,L => Some (Above Leaves (Active Dup a []))
  | Dup,F => Some (Across Fork2 (Active Dup a []) (Active Dup b []))
  | Dup,C => Some (Across Cell2 (Active Dup a []) (Active Dup b []))
  | Zip,L => Some (Active ZipL b [a])
  | Zip,F => Some (Active ZipF u [a;b])
  | ZipL,L => Some (Passive [Leaf (Cell b a)])
  | ZipF,F => Some (Across Fork1 (Active Zip u [a]) (Active Zip v [b]))
  | Swap,E => Some (Active ExchangeF a [])
  | Swap,Digit false => Some (Active DescendF b [a])
  | ExchangeF,F => Some (Passive [Fork b a])
  | ExchangeF,L => Some (Passive [Leaf a])
  | DescendF,F => Some (Active RepCount u [a;b;Nil;Nil])
  | RepCount,Digit false => Some (Active RepCount a [b;u;Bit false v;Bit false z])
  | RepCount,E => Some (Across Fork1 (Active Swap u [a]) (Active Swap v [b]))
  | Exchange,E => Some (Active AtFork a [])
  | Exchange,Digit false => Some (Active TakeFork b [a])
  | AtFork,F => Some (Above Siblings (Active Align a [b]))
  | TakeFork,F => Some (Active SendCount u [a;b;Nil;Nil])
  | SendCount,Digit false => Some (Active SendCount a [b;u;Bit false v;Bit false z])
  | SendCount,E => Some (Across Fork1 (Active Exchange u [a]) (Active Exchange v [b]))
  | Align,F => Some (Active AlignF u [a;b])
  | Align,L => Some (Active AlignL b [a])
  | AlignF,F => Some (Across Fork2 (Active Align u [a]) (Active Align v [b]))
  | AlignL,L => Some (Across Partners (Active Dup b []) (Active Dup a []))
  | Plus false,E => Some (Passive [a])
  | Plus true,E => Some (Active Increment a [])
  | Plus c,Digit bit => Some (Active (Await c bit) b [a])
  | Await c bit,E => Some (if c && bit then Above (DigitOut false) (Active Increment a [])
                            else Passive [Bit (xorb c bit) a])
  | Await c bit,Digit digit =>
      Some (Above (DigitOut (xorb (xorb c bit) digit))
        (Active (Plus ((c && bit) || (digit && (c || bit)))) b [a]))
  | Increment,E => Some (Passive [Bit true Nil])
  | Increment,Digit false => Some (Passive [Bit true a])
  | Increment,Digit true => Some (Above (DigitOut false) (Active Increment a []))
  | AddMap,L => Some (Active AddLeaf b [a])
  | AddMap,F => Some (Active AddFork u [a;b])
  | AddLeaf,L => Some (Above LeafOut (Active (Plus false) b [a]))
  | AddFork,F => Some (Across Fork1 (Active AddMap u [a]) (Active AddMap v [b]))
  | Erase,E|Erase,B => Some (Passive [])
  | Erase,Digit _|Erase,L => Some (Active Erase a [])
  | Erase,F|Erase,C => Some (Across EmptyPair (Active Erase a []) (Active Erase b []))
  | ZeroTree,E => Some (Passive [Leaf Nil])
  | ZeroTree,Digit false => Some (Active ZeroCount a [Nil;Nil])
  | ZeroCount,Digit false => Some (Active ZeroCount a [Bit false b;Bit false u])
  | ZeroCount,E => Some (Across Fork1 (Active ZeroTree a []) (Active ZeroTree b []))
  | CompareBanks,L => Some (Active OtherLeaf b [a])
  | CompareBanks,F => Some (Active OtherFork u [a;b])
  | OtherFork,F => Some (Across Fork2 (Active CompareBanks u [a]) (Active CompareBanks v [b]))
  | OtherLeaf,L => Some (Active RecordL b [a])
  | RecordL,C => Some (Active RecordR u [a;b])
  | RecordR,C => Some (Active (CompareL false) u [a;Nil;Nil;v;b])
  | CompareL gt,Digit bit => Some (Active (CompareR gt bit) b [a;Bit bit u;v;z;x])
  | CompareL gt,E => Some (Active (DrainR gt) a [b;u;v;z])
  | CompareR gt l,Digit r => Some (Active (CompareL (update_gt gt l r)) b [a;u;Bit r v;z;x])
  | CompareR gt l,E => Some (Active (CompareL (update_gt gt l false)) a [Nil;b;u;v;z])
  | DrainR gt,Digit r => Some (Active (DrainR (update_gt gt false r)) a [b;Bit r u;v;z])
  | DrainR gt,E => Some (Active (ReverseL gt) a [Nil;b;u;v])
  | ReverseL gt,Digit bit => Some (Active (ReverseL gt) a [Bit bit b;u;v;z])
  | ReverseL gt,E => Some (Active (ReverseR gt) b [Nil;a;u;v])
  | ReverseR gt,Digit bit => Some (Active (ReverseR gt) a [Bit bit b;u;v;z])
  | ReverseR gt,E => Some (Passive
      (if gt then [Leaf (Cell a v);Leaf (Cell b u)] else [Leaf (Cell b u);Leaf (Cell a v)]))
  | _,_ => None end.

Fixpoint edge_list r :=
  match r with Passive xs => flat_map wires xs
  | Active _ t xs => wires t ++ flat_map wires xs | Above _ x => edge_list x
  | Across _ l r => edge_list l ++ edge_list r end.
Fixpoint new_agents r :=
  match r with Passive xs => fold_right Nat.add 0 (map agents xs)
  | Active _ t xs => S (agents t + fold_right Nat.add 0 (map agents xs))
  | Above u x => (match u with Siblings|DigitOut _|LeafOut => 1 | _ => 2 end)+new_agents x
  | Across j l r => (match j with Fork1 => 1 | Partners => 4 | EmptyPair|DiscardLeft => 0 | _ => 2 end) + new_agents l + new_agents r end.
Fixpoint correct_ports r :=
  match r with Passive _ => True | Active c _ xs => length xs = inports c
  | Above _ x => correct_ports x | Across _ x y => correct_ports x /\ correct_ports y end.
Lemma local_integrity c h r : local c h = Some r ->
  Permutation (edge_list r) (seq 0 (arity h + inports c)) /\
  new_agents r <= 6 /\ correct_ports r.
Proof.
  destruct c,h; repeat match goal with b:bool |- _ => destruct b end; cbn; intros H; inversion H; subst; cbn;
  try (split; [apply NoDup_Permutation | repeat split; cbn; lia]);
  try (repeat constructor; simpl; intuition congruence); simpl; intuition congruence.
Qed.

Fixpoint wire_region env r :=
  match r with Passive xs => Passive (map (plug env) xs)
  | Active c t xs => Active c (plug env t) (map (plug env) xs)
  | Above a x => Above a (wire_region env x)
  | Across a x y => Across a (wire_region env x) (wire_region env y) end.
Definition contract_pair c t xs :=
  match inspect t with None => None | Some (h,ch) =>
    if length xs =? inports c then option_map (wire_region (ch++xs)) (local c h)
    else None end.
Fixpoint round r : region * nat :=
  match r with Passive _ => (r,0)
  | Active c t xs => match contract_pair c t xs with
    | None => (r,0) | Some s => (s,1) end
  | Above a x => let '(s,w) := round x in (Above a s,w)
  | Across a l r => let '(x,v) := round l in let '(y,w) := round r in
    (Across a x y,v+w) end.
Fixpoint rounds k r : region * nat :=
  match k with 0 => (r,0) | S j => let '(s,v) := round r in
    let '(t,w) := rounds j s in (t,v+w) end.
Definition finish1 u xs :=
  match u,xs with Bits b,[x;y] => Some [Bit b x;Bit b y]
  | Leaves,[x;y] => Some [Leaf x;Leaf y] | Siblings,[x;y] => Some [Fork x y]
  | DigitOut b,[x] => Some [Bit b x] | LeafOut,[x] => Some [Leaf x]
  | _,_ => None end.
Definition finish2 b xs ys :=
  match b,xs,ys with Fork1,[l],[r] => Some [Fork l r]
  | Fork2,[a;b],[x;y] => Some [Fork a x;Fork b y]
  | Cell2,[a;b],[x;y] => Some [Cell a x;Cell b y]
  | Partners,[a;b],[x;y] => Some [Leaf (Cell a x);Leaf (Cell y b)]
  | EmptyPair,[],[] => Some []
  | Stash,[x;a],[y;b] => Some [Cell x a;Cell y b]
  | DiscardLeft,[],[y] => Some [y]
  | _,_,_ => None end.
Fixpoint outputs r :=
  match r with Passive xs => Some xs | Active _ _ _ => None
  | Above a x => match outputs x with Some xs => finish1 a xs | _ => None end
  | Across a l r => match outputs l, outputs r with
    | Some xs,Some ys => finish2 a xs ys | _,_ => None end end.
Definition completes r d w xs := exists s, rounds d r = (s,w) /\ outputs s = Some xs.

Lemma rounds_above k u r : rounds k (Above u r) =
  let '(s,w) := rounds k r in (Above u s,w).
Proof.
  revert r; induction k; intros; cbn; auto.
  destruct (round r) as [s w]; rewrite IHk; destruct (rounds k s); reflexivity.
Qed.
Lemma rounds_across k u l r : rounds k (Across u l r) =
  let '(x,v) := rounds k l in let '(y,w) := rounds k r in (Across u x y,v+w).
Proof.
  revert l r; induction k; intros; cbn; auto.
  destruct (round l) as [x v],(round r) as [y w]; rewrite IHk.
  destruct (rounds k x),(rounds k y); f_equal; lia.
Qed.
Lemma outputs_stable r xs : outputs r = Some xs -> round r = (r,0).
Proof.
  revert xs; induction r; intros out H; auto; cbn in H; try discriminate.
  - destruct (outputs r) eqn:E0; [|discriminate].
    cbn; now rewrite (IHr _ eq_refl).
  - destruct (outputs r1) eqn:E1,(outputs r2) eqn:E2; try discriminate.
    cbn; now rewrite (IHr1 _ eq_refl),(IHr2 _ eq_refl).
Qed.
Lemma rounds_plus k j r : rounds (k+j) r =
  let '(s,v) := rounds k r in let '(t,w) := rounds j s in (t,v+w).
Proof.
  revert r; induction k; intros; cbn; [destruct (rounds j r); reflexivity|].
  destruct (round r) as [s v]. rewrite IHk; destruct (rounds k s) as [t w].
  destruct (rounds j t); f_equal; lia.
Qed.
Lemma wait d w r xs : completes r d w xs -> forall k, d <= k -> completes r k w xs.
Proof.
  intros [s [R Out]] k H. replace k with (d+(k-d)) by lia.
  exists s; split; auto. rewrite rounds_plus,R.
  assert (T : forall n, rounds n s = (s,0)).
  { induction n; cbn; auto; now rewrite (outputs_stable _ _ Out),IHn. }
  rewrite T,Nat.add_0_r; reflexivity.
Qed.
Lemma next c t xs r d w ys :
  contract_pair c t xs = Some r -> completes r d w ys ->
  completes (Active c t xs) (S d) (S w) ys.
Proof. intros E [s [R Out]]; exists s; split; auto; cbn; now rewrite E,R. Qed.
Lemma passive xs : completes (Passive xs) 0 0 xs.
Proof. exists (Passive xs); auto. Qed.
Lemma wrap_result u r d w xs ys :
  completes r d w xs -> finish1 u xs = Some ys -> completes (Above u r) d w ys.
Proof. intros [s [R Out]] H; exists (Above u s); split;
  [now rewrite rounds_above,R|cbn; now rewrite Out]. Qed.
Lemma join_result b l r d v w xs ys zs :
  completes l d v xs -> completes r d w ys -> finish2 b xs ys = Some zs ->
  completes (Across b l r) d (v+w) zs.
Proof. intros [x [Rx Ox]] [y [Ry Oy]] H; exists (Across b x y); split;
  [now rewrite rounds_across,Rx,Ry|cbn; now rewrite Ox,Oy]. Qed.

Inductive copyable : tree -> Prop :=
| dn : copyable Nil | db : copyable Blank
| dw b t : copyable t -> copyable (Bit b t)
| dl t : copyable t -> copyable (Leaf t)
| df x y : copyable x -> copyable y -> copyable (Fork x y)
| dc x y : copyable x -> copyable y -> copyable (Cell x y).

Fixpoint height t :=
  match t with Bit _ x|Leaf x|LastFrame x => S (height x)
  | Fork x y|Cell x y|LeftFrame x y => S (Nat.max (height x) (height y))
  | RightFrame x y k => S (Nat.max (height x) (Nat.max (height y) (height k)))
  | _ => 1 end.
Theorem copy_exact t : copyable t ->
  completes (Active Dup t []) (height t) (agents t) [t;t].
Proof.
  induction 1; cbn [height agents].
  all: eapply next; [reflexivity|].
  all: try apply passive.
  all: try solve [eapply wrap_result; [eassumption|reflexivity]].
  all: eapply join_result; [eapply wait; [eassumption|apply Nat.le_max_l] |
    eapply wait; [eassumption|apply Nat.le_max_r] | reflexivity].
Qed.

From PTSrk.ExplicitPTS Require Routing.
From Equations Require Import Equations.

Fixpoint encode {A h} (f : A -> tree) (t : Routing.bank A h) :=
  match t with Routing.lane x => Leaf (f x)
  | Routing.fork l r => Fork (encode f l) (encode f r) end.
Theorem zip_exact {A B h} (f : A -> tree) (g : B -> tree) (t : Routing.bank A h) :
  forall (u : Routing.bank B h),
  completes (Active Zip (encode f t) [encode g u])
    (2*S h) (2*(2^(S h)-1))
    [encode (fun p => Cell (f (fst p)) (g (snd p))) (Routing.zip t u)].
Proof.
  induction t as [x|h l IHl r IHr]; intros u.
  - dependent elimination u; cbn; do 2 (eapply next; [reflexivity|]); apply passive.
  - dependent elimination u as [Routing.fork x y]. rename h0 into h.
    replace (2*S (S h)) with (S (S (2*S h))) by lia.
    replace (2*(2^S (S h)-1)) with (S (S (2*(2^S h-1)+2*(2^S h-1))))
      by (cbn; pose proof (Nat.pow_nonzero 2 h ltac:(lia)); lia).
    cbn [Routing.zip Routing.left_bank Routing.right_bank encode].
    do 2 (eapply next; [reflexivity|]).
    eapply join_result; [apply IHl|apply IHr|reflexivity].
Qed.

Fixpoint count n := match n with 0 => Nil | S k => Bit false (count k) end.
Lemma distribute_count n : forall a b l r d v out,
  completes (Across Fork1 (Active Swap (count (n+a)) [l]) (Active Swap (count (n+b)) [r]))
    d v out ->
  completes (Active RepCount (count n) [l;r;count a;count b])
    (S n+d) (S n+v) out.
Proof.
  induction n; intros; cbn [Nat.add count] in *.
  all: eapply next; [reflexivity|].
  - exact H.
  - specialize (IHn (S a) (S b) l r d v out).
    rewrite !Nat.add_succ_r in IHn. exact (IHn H).
Qed.

Fixpoint swap_depth j := match j with 0 => 2 | S k => 3+k+swap_depth k end.
Fixpoint swap_work j := match j with 0 => 2 | S k => 3+k+2*swap_work k end.
Theorem swap_exact {A h} (f : A -> tree) (t : Routing.bank A h) :
  forall j, j<h ->
  completes (Active Swap (count j) [encode f t])
    (swap_depth j) (swap_work j) [encode f (Routing.swap t j)].
Proof.
  induction t as [x|h l IHl r IHr]; intros [|j] Range; try lia.
  - cbn; do 2 (eapply next; [reflexivity|]); apply passive.
  - cbn [swap_depth swap_work Routing.swap encode]. cbn [count].
    replace (3+j+2*swap_work j) with (S (S (S j+(swap_work j+swap_work j)))) by lia.
    replace (3+j+swap_depth j) with (S (S (S j+swap_depth j))) by lia.
    do 2 (eapply next; [reflexivity|]).
    change (completes (Active RepCount (count j) [encode f l;encode f r;count 0;count 0])
      (S j+swap_depth j) (S j+(swap_work j+swap_work j))
      [Fork (encode f (Routing.swap l j)) (encode f (Routing.swap r j))]).
    apply distribute_count. rewrite Nat.add_0_r.
    eapply join_result; [apply IHl; lia|apply IHr; lia|reflexivity].
Qed.
Lemma swap_bounds j : swap_depth j <= (j+2)*(j+2) /\ swap_work j+ j+4 <= 6*2^j.
Proof. induction j as [|j [D W]]; cbn; [lia|nia]. Qed.

Lemma distribute_exchange n : forall a b l r d v out,
  completes (Across Fork1 (Active Exchange (count (n+a)) [l]) (Active Exchange (count (n+b)) [r]))
    d v out ->
  completes (Active SendCount (count n) [l;r;count a;count b]) (S n+d) (S n+v) out.
Proof.
  induction n; intros; cbn [Nat.add count] in *.
  all: eapply next; [reflexivity|].
  - exact H.
  - specialize (IHn (S a) (S b) l r d v out).
    rewrite !Nat.add_succ_r in IHn. exact (IHn H).
Qed.

Definition cell_pair {A} (f:A->tree) (p:A*A) := Cell (f (fst p)) (f (snd p)).
Lemma align_exact {A h} (f:A->tree) m (t:Routing.bank A h) :
  (forall x, copyable (f x) /\ height (f x)<=m /\ agents (f x)<=m) ->
  forall u : Routing.bank A h, exists v,
  completes (Active Align (encode f t) [encode f u]) (2*S h+m) v
    [encode (cell_pair f) (Routing.zip t u);encode (cell_pair f) (Routing.zip u t)] /\
  v+2 <= (2*m+4)*2^h.
Proof.
  intros B; induction t as [x|h l IHl r IHr]; intros u.
  - dependent elimination u as [Routing.lane y].
    destruct (B x) as [Cx [Hx Ax]], (B y) as [Cy [Hy Ay]].
    eexists; split.
    + replace (2*S 0+m) with (S (S m)) by lia. do 2 (eapply next; [reflexivity|]).
      eapply join_result; [eapply wait; [apply copy_exact; exact Cx|exact Hx] |
        eapply wait; [apply copy_exact; exact Cy|exact Hy] |reflexivity].
    + change (S (S (agents (f x)+agents (f y)))+2 <= (2*m+4)*1); lia.
  - dependent elimination u as [Routing.fork a b]; rename h0 into h.
    destruct (IHl a) as [v [V Bv]], (IHr b) as [w [W Bw]]. exists (S (S (v+w))); split.
    + replace (2*S (S h)+m) with (S (S (2*S h+m))) by lia.
      do 2 (eapply next; [reflexivity|]).
      eapply join_result; [exact V|exact W|reflexivity].
    + rewrite Nat.pow_succ_r'; nia.
Qed.

Lemma zip_self_swap {A h} (l r:Routing.bank A h) :
  Routing.exchange (Routing.fork l r) 0 = Routing.fork (Routing.zip l r) (Routing.zip r l).
Proof. reflexivity. Qed.

(** A fused exchange avoids a barrier between copying and routing.
    At the selected depth it connects the two sibling roots to the two
    inspectors. At a corresponding pair of leaves it starts both copies
    in parallel and cross-connects their output wires to the two records. *)
Theorem partner_stage {A h} (f:A->tree) m (t:Routing.bank A h) :
  (forall x, copyable (f x) /\ height (f x)<=m /\ agents (f x)<=m) ->
  forall j, j<h -> exists v,
  completes (Active Exchange (count j) [encode f t])
    (swap_depth j+2*S h+m) v [encode (cell_pair f) (Routing.exchange t j)] /\
  v+j+4 <= (2*m+10)*2^h.
Proof.
  intros B; induction t as [x|h l IHl r IHr]; intros [|j] Range; try lia.
  - destruct (align_exact f m l B r) as [v [V Bv]].
    exists (S (S v)); split.
    + eapply wait with (d:=S (S (2*S h+m))); [|cbn [swap_depth];lia].
      do 2 (eapply next; [reflexivity|]); eapply wrap_result; [exact V|reflexivity].
    + pose proof (Nat.pow_nonzero 2 h ltac:(lia)); rewrite Nat.pow_succ_r'; nia.
  - destruct (IHl j ltac:(lia)) as [v [V Bv]], (IHr j ltac:(lia)) as [w [W Bw]].
    exists (3+j+(v+w)); split.
    + eapply wait with (d:=S (S (S j+(swap_depth j+2*S h+m)))); [|cbn [swap_depth];lia].
      replace (3+j+(v+w)) with (S (S (S j+(v+w)))) by lia.
      do 2 (eapply next; [reflexivity|]).
      match goal with |- completes _ _ _ ?out => change (completes (Active SendCount (count j) [encode f l;encode f r;count 0;count 0])
        (S j+(swap_depth j+2*S h+m)) (S j+(v+w)) out) end.
      apply distribute_exchange. rewrite Nat.add_0_r.
      eapply join_result; [exact V|exact W|reflexivity].
    + rewrite Nat.pow_succ_r'; nia.
Qed.


Theorem erase_exact t : copyable t -> completes (Active Erase t []) (height t) (agents t) [].
Proof.
  induction 1; cbn [height agents].
  all: eapply next; [reflexivity|].
  all: try apply passive; try assumption.
  all: eapply join_result; [eapply wait; [eassumption|apply Nat.le_max_l] |
    eapply wait; [eassumption|apply Nat.le_max_r] | reflexivity].
Qed.
Fixpoint zero_tree k := match k with 0 => Leaf Nil | S j => Fork (zero_tree j) (zero_tree j) end.
Lemma zero_count k : forall a b d v out,
  completes (Across Fork1 (Active ZeroTree (count (k+a)) []) (Active ZeroTree (count (k+b)) []))
    d v out -> completes (Active ZeroCount (count k) [count a;count b]) (S k+d) (S k+v) out.
Proof.
  induction k; intros; cbn [Nat.add count] in *. all: eapply next; [reflexivity|].
  - exact H.
  - specialize (IHk (S a) (S b) d v out). rewrite !Nat.add_succ_r in IHk; exact (IHk H).
Qed.
Fixpoint zero_depth k := match k with 0 => 1 | S j => 2+j+zero_depth j end.
Fixpoint zero_work k := match k with 0 => 1 | S j => 2+j+2*zero_work j end.
Lemma zero_generated k : completes (Active ZeroTree (count k) []) (zero_depth k) (zero_work k) [zero_tree k].
Proof.
  induction k; cbn [zero_depth zero_work zero_tree count].
  - eapply next; [reflexivity|apply passive].
  - replace (2+k+2*zero_work k) with (S (S k+(zero_work k+zero_work k))) by lia.
    replace (2+k+zero_depth k) with (S (S k+zero_depth k)) by lia.
    eapply next; [reflexivity|].
    change (completes (Active ZeroCount (count k) [count 0;count 0])
      (S k+zero_depth k) (S k+(zero_work k+zero_work k)) [Fork (zero_tree k) (zero_tree k)]).
    apply zero_count; rewrite Nat.add_0_r; eapply join_result; [exact IHk|exact IHk|reflexivity].
Qed.
Lemma generation_cost k : zero_depth k <=(k+2)*(k+2) /\ zero_work k+k+3 <= 4*2^k.
Proof. induction k as [|k [D W]]; cbn; [lia|nia]. Qed.
