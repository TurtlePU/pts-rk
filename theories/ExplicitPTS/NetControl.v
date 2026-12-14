From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetCompare.
From PTSrk.ExplicitPTS Require SortingNetwork Routing PRAMProgram.
From Equations Require Import Equations.
Import ListNotations.

(** A returned zero-, one- or two-root tuple is a positive agent with
    those auxiliary wires. A join first inspects its left return agent
    and then its right return agent. The computation on the right runs
    during the wait for the left. *)
Inductive difference := Difference | Less | Equal | Decrement.
Definition borrow (x y q:bool) := if x then y && q else y || q.
Definition next_flag mode x y q := match mode with
  | Equal => q && Bool.eqb x y | _ => borrow x y q end.
Definition digit_out mode (x y q:bool) t := match mode with
  | Difference|Decrement => Bit (xorb (xorb x y) q) t | _ => t end.
Definition boolean (b:bool) := if b then Bit true Nil else Nil.
Inductive local_map := Normalize | Halve | Arithmetic (op:PRAMProgram.arithmetic) | SelectValue | BlankZero.
Inductive control := Local (op:NetExchange.op) | Sort (ascending:bool) | Merge (ascending:bool) | Propagate | OpenLeft | OpenRight | Fill | Choose | SplitFilled | LastFilled
  | Gather | Mark | MarkPacket | MarkKey | MarkData
  | ReplyMap | ReplyL | ReplyF | ReplyPacket | ReplyKey | MemoryReply | RequestReply | PadReply
  | UseCarry | CarryValue | EqLeft (same:bool) | EqRight (same digit:bool) | EqTail (same:bool) | Access | TagBank (request:bool) | WriteBank | Strip | StripPacket
  | Multiply | LowBits (md:difference) (q:bool) | HighBits (md:difference) (q x:bool) | TailBits (md:difference) (q:bool)
  | ReverseBits | TestIndex | TestFlag (x:bool) | ChooseWord | HalfWord | Compute (op:PRAMProgram.arithmetic) | DropZeros | MapLanes (m:local_map) | SelectFirst | SelectSecond
  | Broadcast | FetchPair | FetchArgs | FetchRows | Unwrap | UnwrapCell | UseDefault
  | First | Second | ZipBanks | EnumerateBank | FillBlank | JoinBanks | OpenBank | CountBank | CountWord | SumCounts | FirstBank.
Inductive post := Build (frame:unary) | StartMerge (dir:bool) | MergeChildren (dir:bool)
  | InitialValue | AfterPropagation | Divide (l r:tree) | Restore (x:tree) | Rejoin (l:tree) | Keep (t:tree)
  | Ordered | BankCopies | Marked (orig:tree) | Propagated (orig:tree) | SortReplies | StartGather | TagChildren (request:bool) (l r:tree) | StoreValue (value:tree) | StripKeys | MulCopies (rest acc:tree) | MulNext (rest shifted:tree)
  | AddFlag (q:bool) | ContinueTest (x:bool) (tail:tree) | Canonical | StripZeros | BroadcastBoth (l r:tree) | Fetched (default:tree)
  | UnwrapBoth (l r:tree) | EnumerateBoth (l r:tree) | AddCounts.
Inductive task :=
| Done (xs:list tree)
| Job (c:control) (focus:tree) (args:list tree)
| Wait (k:post) (child:task)
| Join (k:binary) (l r:task)
| Waiting (k:binary) (left_roots:list tree) (r:task).

Fixpoint connect r :=
  match r with Passive xs => Done xs | Active c t xs => Job (Local c) t xs
  | Above u x => Wait (Build u) (connect x) | Across b x y => Join b (connect x) (connect y) end.
Definition unary_return k xs :=
  match k,xs with
  | Build u,_ => option_map Done (finish1 u xs)
  | StartMerge dir,[t] => Some (Job (Merge dir) t [])
  | MergeChildren dir,[l;r] =>
    let '(a,b) := if dir then (l,r) else (r,l) in
    Some (Join Fork1 (Job (Merge dir) a []) (Job (Merge dir) b []))
  | InitialValue,[a;b] => Some (Done [Leaf a;b])
  | AfterPropagation,[x;y] => Some (Job OpenLeft x [y])
  | Divide l r,[a;b] => Some (Join Fork1 (Job Fill l [a]) (Job Fill r [b]))
  | Restore x,[] => Some (Done [Leaf (Leaf x)])
  | Rejoin l,[t] => Some (Job SplitFilled t [l])
  | Keep t,[] => Some (Done [t])
  | Ordered,[sorted] => Some (Wait BankCopies (Job (Local Dup) sorted []))
  | BankCopies,[orig;scratch] => Some (Wait (Marked orig) (Job Mark scratch []))
  | Marked orig,[marks] => Some (Wait (Propagated orig) (Job Propagate marks []))
  | Propagated orig,[bank;last] => Some (Wait SortReplies
      (Join DiscardLeft (Job (Local Erase) last []) (Job ReplyMap orig [bank])))
  | SortReplies,[t] => Some (Job (Sort true) t [])
  | StartGather,[t] => Some (Job Gather t [])
  | TagChildren req l r,[a;b] => Some (Join Fork1 (Job (TagBank req) l [Bit false a])
                                                   (Job (TagBank req) r [Bit true b]))
  | StoreValue v,[addr;home] => Some (Done [Leaf (Cell (Bit false addr) (Cell home v))])
  | StripKeys,[t] => Some (Job Strip t [])
  | MulCopies rest acc,[a;b] => Some (Wait (MulNext rest (Bit false b)) (Job (Local (Plus false)) a [acc]))
  | MulNext rest shifted,[v] => Some (Job Multiply rest [shifted;v])
  | AddFlag q,[v] => Some (Done [boolean q;v])
  | ContinueTest x tail,[flag;index] => Some (Job (TestFlag x) flag [tail;index])
  | Canonical,[v] => Some (Wait StripZeros (Job ReverseBits v [Nil]))
  | StripZeros,[v] => Some (Job DropZeros v [])
  | BroadcastBoth l r,[a;b] => Some (Join Fork1 (Job Broadcast l [a]) (Job Broadcast r [b]))
  | Fetched def,[t] => Some (Job FetchRows t [def])
  | UnwrapBoth l r,[a;b] => Some (Join Fork1 (Job Unwrap l [a]) (Job Unwrap r [b]))
  | AddCounts,[t]=>Some(Job SumCounts t [])
  | EnumerateBoth l r,[a;b] => Some (Join Fork1 (Job EnumerateBank l [Bit false a]) (Job EnumerateBank r [Bit true b]))
  | _,_ => None end.
Definition calculation op x y := match op with
  | PRAMProgram.Plus=>Job (Local (Plus false)) x [y]
  | PRAMProgram.Minus=>Job (LowBits Difference false) x [y;Nil]
  | PRAMProgram.Times=>Job Multiply y [x;Nil]
  | PRAMProgram.Smaller=>Job (LowBits Less false) x [y;Nil]
  | PRAMProgram.Same=>Job (LowBits Equal true) x [y;Nil]
  | PRAMProgram.Bit=>Job TestIndex x [y] end.
Definition finish_bits md (q:bool) rev := match md with
  | Less|Equal => Wait (Keep (boolean q)) (Job (Local Erase) rev [])
  | Difference => if q then Wait (Keep Nil) (Job (Local Erase) rev []) else Job ReverseBits rev [Nil]
  | Decrement => Wait (AddFlag q) (Job ReverseBits rev [Nil]) end.
Definition invoke c t xs :=
  match c with Local op => option_map connect (contract_pair op t xs)
  | Sort dir => match t,xs with Leaf w,[] => Some (Done [Leaf w])
    | Fork l r,[] => Some (Wait (StartMerge dir) (Join Fork1 (Job (Sort true) l []) (Job (Sort false) r [])))
    | _,_ => None end
  | Merge dir => match t,xs with Leaf w,[] => Some (Done [Leaf w])
    | Fork l r,[] => Some (Wait (MergeChildren dir) (Job (Local CompareBanks) l [r]))
    | _,_ => None end
  | Propagate => match t,xs with
    | Leaf x,[] => Some (Wait InitialValue (Job (Local Dup) x []))
    | Fork l r,[] => Some (Wait AfterPropagation (Join Stash (Job Propagate l []) (Job Propagate r [])))
    | _,_ => None end
  | OpenLeft => match t,xs with Cell l last,[r] => Some (Job OpenRight r [l;last]) | _,_ => None end
  | OpenRight => match t,xs with Cell r last,[l;init] =>
      Some (Wait (Rejoin l) (Job Fill (Fork r (Leaf last)) [init])) | _,_ => None end
  | SplitFilled => match t,xs with Fork r last,[l] => Some (Job LastFilled last [l;r]) | _,_ => None end
  | LastFilled => match t,xs with Leaf last,[l;r] => Some (Done [Fork l r;last]) | _,_ => None end
  | Fill => match t,xs with
    | Leaf x,[init] => Some (Job Choose x [init])
    | Fork l r,[init] => Some (Wait (Divide l r) (Job (Local Dup) init []))
    | _,_ => None end
  | Choose => match t,xs with
    | Nil,[init] => Some (Done [Leaf init])
    | Leaf x,[init] => Some (Wait (Restore x) (Job (Local Erase) init []))
    | _,_ => None end
  | Gather => match t,xs with
    | Fork l r,[] => Some (Wait Ordered (Job (Sort true) (Fork l r) []))
    | Leaf x,[] => Some (Wait Ordered (Job (Sort true) (Leaf x) [])) | _,_ => None end
  | Mark => match t,xs with Fork l r,[] => Some (Join Fork1 (Job Mark l []) (Job Mark r []))
    | Leaf a,[] => Some (Job MarkPacket a []) | _,_ => None end
  | MarkPacket => match t,xs with Cell k data,[] => Some (Job MarkKey k [data]) | _,_ => None end
  | MarkKey => match t,xs with Bit false addr,[data] => Some (Job MarkData data [addr])
    | Bit true addr,[data] => Some (Wait (Keep (Leaf Nil)) (Job (Local Erase) (Cell addr data) []))
    | _,_ => None end
  | MarkData => match t,xs with Cell home v,[addr] =>
    Some (Wait (Keep (Leaf (Leaf (Cell addr v)))) (Job (Local Erase) home [])) | _,_ => None end
  | ReplyMap => match t,xs with Leaf a,[b] => Some (Job ReplyL b [a])
    | Fork l r,[b] => Some (Job ReplyF b [l;r]) | _,_ => None end
  | ReplyF => match t,xs with Fork a b,[l;r] =>
    Some (Join Fork1 (Job ReplyMap l [a]) (Job ReplyMap r [b])) | _,_ => None end
  | ReplyL => match t,xs with Leaf carry,[a] => Some (Job ReplyPacket a [carry]) | _,_ => None end
  | ReplyPacket => match t,xs with Cell key data,[carry] => Some (Job ReplyKey key [data;carry]) | _,_ => None end
  | ReplyKey => match t,xs with Bit mem addr,[data;carry] =>
      Some (Job (if mem then RequestReply else MemoryReply) data [addr;carry]) | _,_ => None end
  | MemoryReply => match t,xs with Cell home value,[addr;carry] =>
      Some (Wait (Keep (Leaf (Cell home (Leaf value)))) (Job (Local Erase) (Cell addr carry) []))
      | _,_ => None end
  | RequestReply => match t,xs with Cell home pad,[addr;carry] =>
      Some (Job PadReply pad [addr;home;carry]) | _,_ => None end
  | PadReply => match t,xs with Nil,[addr;home;carry] => Some (Job UseCarry carry [addr;home]) | _,_ => None end
  | UseCarry => match t,xs with Nil,[addr;home] =>
      Some (Wait (Keep (Leaf (Cell home Nil))) (Job (Local Erase) addr []))
    | Leaf v,[addr;home] => Some (Job CarryValue v [addr;home]) | _,_ => None end
  | CarryValue => match t,xs with Cell other v,[addr;home] =>
      Some (Job (EqLeft true) addr [other;home;v]) | _,_ => None end
  | EqLeft same => match t,xs with Nil,[other;home;v] => Some (Job (EqTail same) other [home;v])
    | Bit b tl,[other;home;v] => Some (Job (EqRight same b) other [tl;home;v]) | _,_ => None end
  | EqRight same b => match t,xs with
    | Nil,[tl;home;v] => Some (Job (EqLeft (same && negb b)) tl [Nil;home;v])
    | Bit a rest,[tl;home;v] => Some (Job (EqLeft (same && Bool.eqb a b)) tl [rest;home;v])
    | _,_ => None end
  | EqTail same => match t,xs with Bit b tl,[home;v] => Some (Job (EqTail (same && negb b)) tl [home;v])
    | Nil,[home;v] => Some (if same then Done [Leaf (Cell home (Leaf v))]
      else Wait (Keep (Leaf (Cell home Nil))) (Job (Local Erase) v [])) | _,_ => None end
  | Access => match t,xs with
    | Fork l r,[q] => Some (Wait StartGather (Join Fork1
      (Job (TagBank false) (Fork l r) [Bit false Nil]) (Job (TagBank true) q [Bit true Nil])))
    | Leaf a,[q] => Some (Wait StartGather (Join Fork1
      (Job (TagBank false) (Leaf a) [Bit false Nil]) (Job (TagBank true) q [Bit true Nil])))
    | _,_ => None end
  | TagBank req => match t,xs with
    | Leaf a,[home] => Some (if req then Done [Leaf (Cell (Bit true a) (Cell home Nil))]
                        else Wait (StoreValue a) (Job (Local Dup) home []))
    | Fork l r,[home] => Some (Wait (TagChildren req l r) (Job (Local Dup) home []))
    | _,_ => None end
  | WriteBank => match t,xs with
    | Fork l r,[] => Some (Wait StripKeys (Job (Sort true) (Fork l r) []))
    | Leaf a,[] => Some (Wait StripKeys (Job (Sort true) (Leaf a) [])) | _,_ => None end
  | Strip => match t,xs with
    | Fork l r,[] => Some (Join Fork1 (Job Strip l []) (Job Strip r []))
    | Leaf a,[] => Some (Job StripPacket a []) | _,_ => None end
  | StripPacket => match t,xs with Cell addr v,[] => Some (Wait (Keep (Leaf v)) (Job (Local Erase) addr []))
    | _,_ => None end
  | Multiply => match t,xs with
    | Nil,[a;v] => Some (Wait (Keep v) (Job (Local Erase) a []))
    | Bit false rest,[a;v] => Some (Job Multiply rest [Bit false a;v])
    | Bit true rest,[a;v] => Some (Wait (MulCopies rest v) (Job (Local Dup) a [])) | _,_=>None end
  | LowBits m q => match t,xs with Nil,[y;rev] => Some (Job (TailBits m q) y [rev])
    | Bit x tl,[y;rev] => Some (Job (HighBits m q x) y [tl;rev]) | _,_=>None end
  | HighBits m q x => match t,xs with
    | Nil,[tl;rev] => Some (Job (LowBits m (next_flag m x false q)) tl [Nil;digit_out m x false q rev])
    | Bit y rest,[tl;rev] => Some (Job (LowBits m (next_flag m x y q)) tl [rest;digit_out m x y q rev])
    | _,_=>None end
  | TailBits m q => match t,xs with
    | Nil,[rev] => Some (finish_bits m q rev)
    | Bit y rest,[rev] => Some (Job (TailBits m (next_flag m false y q)) rest [digit_out m false y q rev])
    | _,_=>None end
  | ReverseBits => match t,xs with Nil,[acc] => Some (Done [acc])
    | Bit b tl,[acc] => Some (Job ReverseBits tl [Bit b acc]) | _,_=>None end
  | TestIndex => match t,xs with Nil,[index] => Some (Wait (Keep Nil) (Job (Local Erase) index []))
    | Bit x tl,[index] => Some (Wait (ContinueTest x tl) (Job (LowBits Decrement true) index [Nil;Nil])) | _,_=>None end
  | TestFlag x => match t,xs with Nil,[tl;index] => Some (Job TestIndex tl [index])
    | Bit true term,[tl;index] => Some (Wait (Keep (boolean x)) (Job (Local Erase) (Cell term (Cell tl index)) []))
    | _,_=>None end
  | ChooseWord => match t,xs with Nil,[l;r] => Some (Wait (Keep r) (Job (Local Erase) l []))
    | Bit false tl,[l;r] => Some (Job ChooseWord tl [l;r])
    | Bit true tl,[l;r] => Some (Wait (Keep l) (Job (Local Erase) (Cell tl r) [])) | _,_=>None end
  | HalfWord => match t,xs with Nil,[]=>Some(Done [Nil])|Bit _ tl,[] => Some(Done [tl])|_,_=>None end
  | Compute op => match t,xs with Cell x y,[]=>Some (Wait Canonical (calculation op x y))|_,_=>None end
  | DropZeros => match t,xs with Nil,[]=>Some(Done [Nil])|Bit false tl,[]=>Some(Job DropZeros tl [])
      | Bit true tl,[]=>Some(Job ReverseBits (Bit true tl) [Nil])|_,_=>None end
  | FirstBank=>match t,xs with Leaf x,[]=>Some(Done [x])|Fork l r,[]=>Some(Join DiscardLeft (Job(Local Erase)r [])(Job FirstBank l []))|_,_=>None end
  | CountBank=>match t,xs with Leaf x,[]=>Some(Job CountWord x [])|Fork l r,[]=>Some(Wait AddCounts (Join Fork1 (Job CountBank l [])(Job CountBank r [])))|_,_=>None end
  | CountWord=>match t,xs with Blank,[]=>Some(Done [Nil])|Nil,[]=>Some(Done[Bit true Nil])
    |Bit _ tail,[]=>Some(Wait (Keep(Bit true Nil))(Job(Local Erase)tail []))|_,_=>None end
  | SumCounts=>match t,xs with Fork l r,[]=>Some(Job(Local(Plus false))l[r])|_,_=>None end
  | FillBlank=>match t,xs with Blank,[]=>Some(Done [Nil])|Nil,[]=>Some(Done [Nil])|Bit b t,[]=>Some(Done [Bit b t])|_,_=>None end
  | OpenBank=>match t,xs with Leaf w,[]=>Some(Done [w])|Fork l r,[]=>Some(Done [Cell l r])|_,_=>None end
  | JoinBanks=>match t,xs with Cell a b,[]=>Some(Done [Fork a b])|_,_=>None end
  | EnumerateBank => match t,xs with Leaf x,[path]=>Some (Wait (Keep(Leaf path))(Job (Local Erase) x []))
    | Fork l r,[path]=>Some (Wait (EnumerateBoth l r)(Job (Local Dup) path [])) |_,_=>None end
  | First => match t,xs with Cell a b,[]=>Some (Wait (Keep a) (Job (Local Erase) b []))|_,_=>None end
  | Second => match t,xs with Cell a b,[]=>Some (Wait (Keep b) (Job (Local Erase) a []))|_,_=>None end
  | ZipBanks => match t,xs with Cell a b,[]=>Some (Job (Local Zip) a [b])|_,_=>None end
  | MapLanes m => match t,xs with
    | Fork l r,[] => Some (Join Fork1 (Job (MapLanes m) l []) (Job (MapLanes m) r []))
    | Leaf x,[] => Some (Wait (Build LeafOut) (match m with
        Normalize => Wait StripZeros (Job ReverseBits x [Nil]) | Halve => Job HalfWord x [] | Arithmetic op => Job (Compute op) x [] | SelectValue => Job SelectFirst x [] | BlankZero => Job FillBlank x [] end))
    | _,_=>None end
  | SelectFirst => match t,xs with Cell cond p,[] => Some (Job SelectSecond p [cond])|_,_=>None end
  | SelectSecond => match t,xs with Cell l r,[cond]=>Some (Job ChooseWord cond [l;r])|_,_=>None end
  | Broadcast => match t,xs with Leaf x,[v]=>Some (Wait (Keep (Leaf v)) (Job (Local Erase) x []))
    | Fork l r,[v]=>Some (Wait (BroadcastBoth l r) (Job (Local Dup) v []))|_,_=>None end
  | FetchPair => match t,xs with Cell mem rest,[]=>Some(Job FetchArgs rest [mem])|_,_=>None end
  | FetchArgs => match t,xs with Cell qry def,[mem]=>Some(Wait (Fetched def) (Job Access mem [qry]))|_,_=>None end
  | FetchRows => match t,xs with Fork m q,[def]=>Some(Join DiscardLeft (Job (Local Erase) m []) (Job Unwrap q [def]))|_,_=>None end
  | Unwrap => match t,xs with Fork l r,[def]=>Some(Wait (UnwrapBoth l r) (Job (Local Dup) def []))
    | Leaf x,[def]=>Some(Job UnwrapCell x [def])|_,_=>None end
  | UnwrapCell => match t,xs with Cell home opt,[def]=>Some(Join DiscardLeft (Job (Local Erase) home []) (Job UseDefault opt [def]))
    | _,_=>None end
  | UseDefault => match t,xs with Nil,[def]=>Some(Done [Leaf def])
    | Leaf x,[def]=>Some(Wait (Keep (Leaf x)) (Job (Local Erase) def [])) |_,_=>None end end.
Definition interaction (old:task) next :=
  match next with Some t => (t,1) | None => (old,0) end.
Fixpoint tick t :=
  match t with Done _ => (t,0) | Job c x xs => interaction t (invoke c x xs)
  | Wait k x => match x with Done xs => interaction t (unary_return k xs)
    | _ => let '(s,w):=tick x in (Wait k s,w) end
  | Join k x y => let '(b,v):=tick y in
    match x with Done xs => (Waiting k xs b,S v)
    | _ => let '(a,u):=tick x in (Join k a b,u+v) end
  | Waiting k xs y => match y with
    | Done ys => interaction t (option_map Done (finish2 k xs ys))
    | _ => let '(b,v):=tick y in (Waiting k xs b,v) end end.

(** Each nonterminal round contracts all active pairs in the graph. *)
Inductive trace : task -> nat -> nat -> list tree -> Prop :=
| result xs : trace (Done xs) 0 0 xs
| proceed t s d w v xs :
    (forall out,t<>Done out) -> tick t=(s,v) -> trace s d w xs -> trace t (S d) (v+w) xs.
Lemma job c t xs s d w out : invoke c t xs=Some s -> trace s d w out ->
  trace (Job c t xs) (S d) (S w) out.
Proof. intros E R; eapply proceed with (v:=1); [discriminate|cbn; rewrite E;reflexivity|exact R]. Qed.

Lemma wait_trace k t d w xs : trace t d w xs -> forall u d' w' ys,
  unary_return k xs=Some u -> trace u d' w' ys ->
  trace (Wait k t) (S (d+d')) (S (w+w')) ys.
Proof.
  induction 1 as [out|t s d w v out Live E R IH]; intros u e a ys K T.
  - cbn; eapply proceed with (v:=1); [discriminate|cbn;now rewrite K|exact T].
  - specialize (IH _ _ _ _ K T). replace (S (v+w+a)) with (v+S(w+a)) by lia.
    eapply proceed; [discriminate| |exact IH]. destruct t; try (exfalso;eapply Live;reflexivity);
      cbn [tick] in E |- *; now rewrite E.
Qed.
Lemma waiting_trace k xs r e v ys zs : trace r e v ys -> finish2 k xs ys=Some zs ->
  trace (Waiting k xs r) (S e) (S v) zs.
Proof.
  intros R K; induction R as [ys|t s d w v out Live E R IH].
  - eapply proceed with (v:=1); [discriminate|cbn;now rewrite K|constructor].
  - replace (S(v+w)) with (v+S w) by lia.
    eapply proceed; [discriminate| |exact (IH K)].
    destruct t; try (exfalso;eapply Live;reflexivity); cbn [tick] in E |- *;now rewrite E.
Qed.
Lemma join_trace k l d v xs : trace l d v xs -> forall r e w ys zs,
  trace r e w ys -> finish2 k xs ys=Some zs ->
  exists delay, trace (Join k l r) delay (2+v+w) zs /\ delay <= 2+Nat.max d e.
Proof.
  induction 1 as [xs|t s d v a xs Live E R IH]; intros r e w ys zs T K.
  - destruct T as [ys|r s e w a ys Active E R].
    + exists 2; split; [|lia]. eapply proceed with (v:=1); [discriminate|reflexivity|].
      eapply waiting_trace; [constructor|exact K].
    + exists (S (S e)); split; [|lia]. replace (2+0+(a+w)) with (S a+S w) by lia.
      eapply proceed; [discriminate|cbn [tick]; now rewrite E|]. eapply waiting_trace; eauto.
  - destruct T as [ys|r b e w q ys Alive F T].
    + destruct (IH (Done ys) 0 0 ys zs (result ys) K) as [delta [J B]].
      exists (S delta); split; [|lia]. replace (2+(a+v)+0) with ((a+0)+(2+v+0)) by lia.
      eapply proceed; [discriminate| |exact J]. destruct t; try (exfalso;eapply Live;reflexivity);
        cbn [tick] in E |- *; now rewrite E.
    + destruct (IH b e w ys zs T K) as [delta [J B]]. exists (S delta); split; [|lia].
      replace (2+(a+v)+(q+w)) with ((a+q)+(2+v+w)) by lia.
      eapply proceed; [discriminate| |exact J]. destruct t; try (exfalso;eapply Live;reflexivity);
        cbn [tick] in E |- *; cbn [tick] in F; now rewrite F,E.
Qed.

Definition scalar op := match op with RecordL|RecordR|CompareL _|CompareR _ _|
  DrainR _|ReverseL _|ReverseR _ => true | _ => false end.
Definition sequential r := match r with Passive _ => true | Active op _ _ => scalar op | _ => false end.
Lemma local_scalar op h q : scalar op=true -> local op h=Some q -> sequential q=true.
Proof.
  destruct op,h; repeat match goal with b:bool |- _ => destruct b end; cbn;
  intros H E; try discriminate; inversion E;reflexivity.
Qed.
Lemma scalar_step op t xs q : scalar op=true -> contract_pair op t xs=Some q -> sequential q=true.
Proof.
  intros S0; unfold contract_pair; destruct (inspect t) as [[tag ch]|]; [|discriminate].
  destruct (_ =? _); [|discriminate]; destruct (local op tag) as [r|] eqn:E; [|discriminate].
  cbn; intros H; inversion H; subst. pose proof (local_scalar _ _ _ S0 E).
  destruct r; exact H0.
Qed.
Lemma scalar_trace n r w ys : sequential r=true -> completes r n w ys ->
  exists d, trace (connect r) d w ys /\ d<=n.
Proof.
  revert r w; induction n as [|n IH]; intros r w Valid [s [R Out]].
  - cbn in R; inversion R;subst;destruct s; cbn in *;try discriminate.
    inversion Out;subst;exists 0;split;[constructor|lia].
  - destruct r as [xs|op t xs|u x|b x y]; try discriminate.
    + destruct (IH (Passive xs) w eq_refl) as [d [D B]].
      * exists s;split;auto; cbn [rounds round] in R;destruct (rounds n (Passive xs));exact R.
      * exists d;split;auto;lia.
    + cbn [rounds round] in R. destruct (contract_pair op t xs) as [q|] eqn:F.
      * destruct (rounds n q) as [a v] eqn:G; inversion R;subst.
        destruct (IH q v (scalar_step _ _ _ _ Valid F)) as [d [D B]];[eexists;split; eassumption|].
        exists (S d);split;[eapply job; [cbn [invoke];rewrite F;reflexivity|exact D]|lia].
      * destruct (rounds n (Active op t xs)) as [a v] eqn:G; inversion R;subst.
        destruct (IH (Active op t xs) w Valid) as [d [D B]];[eexists;split; eassumption|].
        exists d;split;auto;lia.
Qed.

Lemma scalar_compare {A} (key:A->list bool) (p:A->tree) x y :
  exists d v, trace (Job (Local CompareBanks) (Leaf (item key p x)) [Leaf (item key p y)])
    d v [Leaf (item key p (if by_key key x y then y else x));
         Leaf (item key p (if by_key key x y then x else y))] /\
    d<=3*length(key x)+2*length(key y)+8 /\ v<=3*length(key x)+2*length(key y)+8.
Proof.
  destruct (compare_bits (key x) (key y) false [] [] (p x) (p y)) as [v [V B]].
  destruct (scalar_trace _ (Active (CompareL false) (stream (key x)) [stream (key y);stream [];stream [];p x;p y]) _ _ eq_refl V) as [d [D Bd]].
  exists (4+d),(4+v); split; [|cbn [length] in B;lia].
  do 4 (eapply job; [reflexivity|]).
  unfold by_key,prefer_gt in *; cbn [rev app] in D.
  destruct (number (key x)=?number (key y)) eqn:E.
  - apply Nat.eqb_eq in E; rewrite E,Nat.ltb_irrefl; exact D.
  - destruct (number (key y)<?number (key x)); exact D.
Qed.
Theorem joined_layer {A} (key:A->list bool) (p:A->tree) h x y lo hi :
  layer key h x y lo hi -> forall w, (forall a, length(key a)<=w) ->
  exists d v, trace (Job (Local CompareBanks) (encode (item key p) x) [encode (item key p) y])
    d v [encode (item key p) lo;encode (item key p) hi] /\
  d<=4*h+5*w+8 /\ v+4<=(5*w+12)*2^h.
Proof.
  induction 1; intros w W.
  - destruct (scalar_compare key p x y) as [d [v [T [Bd Bv]]]].
    exists d,v;split;[exact T|]. pose proof (W x);pose proof (W y);cbn [Nat.pow];lia.
  - destruct (IHlayer1 w W) as [dl [vl [L [Dl Vl]]]], (IHlayer2 w W) as [dr [vr [R [Dr Vr]]]].
    destruct (join_trace Fork2 _ _ _ _ L _ _ _ _ _ R eq_refl) as [d [D Bd]].
    exists (S(S d)),(S(S(2+vl+vr)));split.
    + do 2 (eapply job; [reflexivity|]); exact D.
    + rewrite Nat.pow_succ_r'; split;[lia|nia].
Qed.

Definition key_value {A} (key:A->list bool) x := number (key x).
Lemma layer_spec {A h} (key:A->list bool) (x:Routing.bank A h) : forall y,
  let '(lo,hi):=SortingNetwork.split_layer (key_value key) x y in layer key h x y lo hi.
Proof.
  induction x; intros y.
  - dependent elimination y as [Routing.lane b]. cbn [SortingNetwork.split_layer Routing.datum].
    unfold SortingNetwork.small,SortingNetwork.large.
    replace (key_value key a<=?key_value key b) with (negb (by_key key a b))
      by (unfold key_value,by_key; rewrite Nat.leb_antisym;reflexivity).
    pose proof (leaf_layer key a b); destruct (by_key key a b);exact H.
  - dependent elimination y as [Routing.fork l r].
    cbn [SortingNetwork.split_layer Routing.left_bank Routing.right_bank]; specialize (IHx1 l);specialize (IHx2 r).
    destruct (SortingNetwork.split_layer _ x1 l),(SortingNetwork.split_layer _ x2 r);now constructor.
Qed.

Fixpoint merge_span w h := match h with 0 => 1 | S k => merge_span w k+(4*k+5*w+12) end.
Fixpoint merge_work w h := match h with 0 => 1 | S k => 2*merge_work w k+(5*w+12)*2^k+4 end.
Fixpoint sort_span w h := match h with 0 => 1 | S k => sort_span w k+merge_span w (S k)+4 end.
Fixpoint sort_work w h := match h with 0 => 1 | S k => 2*sort_work w k+merge_work w (S k)+4 end.

Lemma merge_trace {A} (key:A->list bool) (p:A->tree) w : (forall x,length (key x)<=w) ->
  forall h dir (t:Routing.bank A h), exists d v,
  trace (Job (Merge dir) (encode (item key p) t) []) d v
    [encode (item key p) (SortingNetwork.merge h (key_value key) dir t)] /\
  d<=merge_span w h /\ v<=merge_work w h.
Proof.
  intros W h; induction h as [|h IH]; intros dir t.
  - dependent elimination t as [Routing.lane a].
    exists 1,1;split;[eapply job;[reflexivity|constructor]|auto].
  - dependent elimination t as [Routing.fork l r].
    pose proof (layer_spec key l r) as Layer.
    destruct (SortingNetwork.split_layer (key_value key) l r) as [lo hi] eqn:Parts.
    destruct (joined_layer key p _ _ _ _ _ Layer w W) as [d [v [Comp [Cd Cv]]]].
    set (a:=if dir then lo else hi). set (b:=if dir then hi else lo).
    destruct (IH dir a) as [da [va [Ta [Da Va]]]], (IH dir b) as [db [vb [Tb [Db Vb]]]].
    destruct (join_trace Fork1 _ _ _ _ Ta _ _ _ _ _ Tb eq_refl) as [dj [J D]].
    exists (S (S (d+dj))),(S (S(v+(2+va+vb)))); split.
    + eapply job; [reflexivity|]. eapply wait_trace with (u:=Join Fork1 (Job (Merge dir) (encode (item key p) a) []) (Job (Merge dir) (encode (item key p) b) [])); [exact Comp| |].
      * unfold unary_return; destruct dir; reflexivity.
      * cbn [SortingNetwork.merge Routing.left_bank Routing.right_bank]; rewrite Parts.
        unfold a,b in J; destruct dir;exact J.
    + cbn [merge_span merge_work];lia.
Qed.
Theorem sort_trace {A} (key:A->list bool) (p:A->tree) w : (forall x,length (key x)<=w) ->
  forall h dir (t:Routing.bank A h), exists d v,
  trace (Job (Sort dir) (encode (item key p) t) []) d v
    [encode (item key p) (SortingNetwork.sort h (key_value key) dir t)] /\
  d<=sort_span w h /\ v<=sort_work w h.
Proof.
  intros W h; induction h as [|h IH]; intros dir t.
  - dependent elimination t as [Routing.lane a].
    exists 1,1;split;[eapply job;[reflexivity|constructor]|auto].
  - dependent elimination t as [Routing.fork l r]. rename h0 into h.
    destruct (IH true l) as [dl [vl [L [Dl Vl]]]], (IH false r) as [dr [vr [R [Dr Vr]]]].
    destruct (join_trace Fork1 _ _ _ _ L _ _ _ _ _ R eq_refl) as [dj [J D]].
    destruct (merge_trace key p w W _ dir
      (Routing.fork (SortingNetwork.sort h (key_value key) true l) (SortingNetwork.sort h (key_value key) false r)))
      as [dm [vm [M [Dm Vm]]]].
    exists (S(S(dj+dm))),(S(S((2+vl+vr)+vm)));split.
    + eapply job; [reflexivity|]. eapply wait_trace; [exact J|reflexivity|exact M].
    + cbn [sort_span sort_work];lia.
Qed.

Lemma merge_budget w h :
  merge_span w h<=(h+1)*(4*h+5*w+13) /\
  merge_work w h+4<=(h+1)*(5*w+16)*2^h.
Proof.
  induction h as [|h [D V]]; cbn [merge_span merge_work Nat.pow]; split;try nia.
Qed.
Theorem sort_budget w h :
  sort_span w h<=(h+1)*(h+1)*(4*h+5*w+18) /\
  sort_work w h+4<=(h+1)*(h+1)*(5*w+20)*2^h.
Proof.
  induction h as [|h [D V]]; [cbn;lia|].
  pose proof (merge_budget w (S h)) as [Md Mv].
  cbn [sort_work sort_span]; rewrite Nat.pow_succ_r' in Mv |- *; split;[clear -D Md;nia|clear -V Mv;nia].
Qed.
