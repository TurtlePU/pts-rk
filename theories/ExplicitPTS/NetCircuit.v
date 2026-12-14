From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetPropagate NetBatch NetGates.
Import ListNotations.

(** Positive program cells. A broadcast/literal cell has a literal bit
    chain at an auxiliary port. Sequential and parallel cells have one
    wire to each subprogram. The interpreter consumes the program cells
    along with their operands. *)
Inductive gate := Identity | Copy | Drop | Left | Right | BroadcastWord (bits:list bool)
  | Literal (bits:list bool) | MapOp (f:local_map) | PairLanes | Fetch | Write | LaneNumbers | CombineBanks | ExposeBank | CountInput | FirstInput.
Inductive code := Op (g:gate) | Seq (p q:code) | Par (p q:code).
Inductive output := One | Two.
Inductive machine :=
| Return (x:tree)
| Begin (p:code) (arg:tree)
| External (shape:output) (job:task)
| After (q:code) (first:machine)
| Unpack (p q:code) (arg:tree)
| Forked (l r:machine)
| GotLeft (x:tree) (r:machine).
Definition gate_job g x :=
  match g with Identity=>Return x | Copy=>External Two (Job (Local Dup) x [])
  | Left=>External One (Job First x []) | Right=>External One (Job Second x [])
  | Drop=>External One (Wait (Keep Nil) (Job (Local Erase) x []))
  | Literal bs=>External One (Wait (Keep (stream bs)) (Job (Local Erase) x []))
  | BroadcastWord bs=>External One (Job Broadcast x [stream bs])
  | MapOp f=>External One (Job (MapLanes f) x [])
  | PairLanes=>External One (Job ZipBanks x []) | Fetch=>External One (Job FetchPair x [])
  | FirstInput=>External One(Job FirstBank x [])
  | CountInput=>External One(Job CountBank x [])
  | ExposeBank=>External One(Job OpenBank x [])
  | CombineBanks=>External One(Job JoinBanks x [])
  | LaneNumbers=>External One(Job EnumerateBank x [Nil])
  | Write=>External One (Job WriteBank x []) end.
Definition pack shape xs := match shape,xs with One,[x]=>Some x | Two,[x;y]=>Some(Cell x y) |_,_=>None end.
Fixpoint round m : machine*nat :=
  match m with Return x=>(m,0)
  | Begin p x=>match p with Op g=>(gate_job g x,1) |Seq p q=>(After q (Begin p x),1)
    |Par p q=>(Unpack p q x,1) end
  | External shape t=>match t with Done xs=>match pack shape xs with Some x=>(Return x,1)|_=>(m,0) end
    |_=>let '(u,w):=tick t in (External shape u,w) end
  | After q a=>match a with Return x=>(Begin q x,1)|_=>let '(b,v):=round a in (After q b,v) end
  | Unpack p q x=>match x with Cell a b=>(Forked (Begin p a)(Begin q b),1)|_=>(m,0) end
  | Forked l r=>let '(b,v):=round r in match l with Return a=>(GotLeft a b,S v)
    |_=>let '(a,u):=round l in(Forked a b,u+v) end
  | GotLeft x r=>match r with Return y=>(Return(Cell x y),1)|_=>let '(b,v):=round r in (GotLeft x b,v) end end.
Inductive runs : machine->nat->nat->tree->Prop :=
| done x : runs (Return x) 0 0 x
| next m s d w v x : (forall y,m<>Return y)->round m=(s,v)->runs s d w x->runs m (S d) (v+w) x.

Lemma embed t d w xs : trace t d w xs -> forall shape y,pack shape xs=Some y ->
  runs (External shape t) (S d) (S w) y.
Proof.
  induction 1 as [out|t s d w v out Live E T IH];intros k y O.
  - eapply next with (v:=1);[discriminate|cbn;now rewrite O|constructor].
  - replace (S(v+w)) with (v+S w) by lia.
    eapply next;[discriminate| |apply (IH _ _ O)].
    destruct t;try (exfalso;eapply Live;reflexivity);cbn [round tick] in *;now rewrite E.
Qed.
Lemma after_trace q m d w x : runs m d w x -> forall e u out,runs (Begin q x) e u out ->
  runs (After q m) (S(d+e)) (S(w+u)) out.
Proof.
  induction 1 as [x|m s d w v x Live E T IH];intros e u out Q.
  - eapply next with(v:=1);[discriminate|reflexivity|exact Q].
  - replace (S(v+w+u)) with (v+S(w+u)) by lia.
    eapply next;[discriminate| |exact(IH _ _ _ Q)].
    destruct m;try (exfalso;eapply Live;reflexivity);cbn [round] in E |- *;now rewrite E.
Qed.
Lemma seq_run p q x y z d v e u : runs (Begin p x) d v y -> runs (Begin q y) e u z ->
  runs (Begin (Seq p q) x) (2+d+e) (2+v+u) z.
Proof. intros P Q;eapply next with(v:=1);[discriminate|reflexivity|eapply after_trace;eauto]. Qed.
Lemma got_left a r d v y : runs r d v y -> runs (GotLeft a r) (S d) (S v) (Cell a y).
Proof.
  induction 1 as [x|m s d w v x Live E T IH].
  - eapply next with(v:=1);[discriminate|reflexivity|constructor].
  - replace (S(v+w)) with (v+S w) by lia.
    eapply next;[discriminate| |exact IH];destruct m;try (exfalso;eapply Live;reflexivity);cbn [round] in E |- *;now rewrite E.
Qed.
Lemma fork_trace l d v x : runs l d v x -> forall r e u y,runs r e u y ->
  exists delay,runs (Forked l r) delay (2+v+u) (Cell x y) /\ delay<=2+Nat.max d e.
Proof.
  induction 1 as [x|m s d w v x Live E T IH];intros r e u y R.
  - destruct R as [y|m s e u a y Alive F R].
    + exists 2;split;[eapply next with(v:=1);[discriminate|reflexivity|apply got_left;constructor]|lia].
    + exists (S(S e));split;[|lia]. replace (2+0+(a+u)) with(S a+S u) by lia.
      eapply next;[discriminate|cbn [round];now rewrite F|apply got_left;exact R].
  - destruct R as [y|r b e u a y Alive F R].
    + destruct (IH _ _ _ _ (done y)) as [z [J B]]. exists(S z);split;[|lia].
      replace (2+(v+w)+0) with((v+0)+(2+w+0)) by lia.
      eapply next;[discriminate| |exact J];destruct m;try(exfalso;eapply Live;reflexivity);cbn [round] in *;now rewrite E.
    + destruct (IH _ _ _ _ R) as [z [J B]]. exists(S z);split;[|lia].
      replace (2+(v+w)+(a+u)) with((v+a)+(2+w+u)) by lia.
      eapply next;[discriminate| |exact J];destruct m;try(exfalso;eapply Live;reflexivity);cbn [round] in *;now rewrite F,E.
Qed.
Lemma par_run p q a b x y d v e u : runs (Begin p a) d v x ->runs (Begin q b) e u y ->
  exists delay,runs (Begin (Par p q) (Cell a b)) delay (4+v+u) (Cell x y) /\ delay<=4+Nat.max d e.
Proof.
  intros P Q;destruct(fork_trace _ _ _ _ P _ _ _ _ Q) as [t [T B]];exists(S(S t));split;[|lia].
  do 2(eapply next with(v:=1);[discriminate|reflexivity|]);exact T.
Qed.
Lemma primitive g x d w y : runs (gate_job g x) d w y ->runs (Begin(Op g)x) (S d) (S w) y.
Proof. intro T;eapply next with(v:=1);[discriminate|reflexivity|exact T]. Qed.
Lemma op_external g x shape t d w outs y : gate_job g x=External shape t ->
  trace t d w outs -> pack shape outs=Some y -> runs (Begin(Op g)x) (2+d) (2+w) y.
Proof. intros E T O;apply primitive;rewrite E;exact (embed _ _ _ _ T _ _ O). Qed.
Definition fan p q:=Seq (Op Copy)(Par p q).
Lemma fan_run p q x a b d v e u : copyable x ->runs (Begin p x) d v a ->runs (Begin q x) e u b ->
  exists dd vv,runs (Begin(fan p q)x) dd vv (Cell a b) /\
  dd<=3*height x+Nat.max d e+8 /\ vv<=3*agents x+v+u+8.
Proof.
  intros C P Q;destruct(joined_copy _ C) as [dc [vc [Cp [D V]]]],(par_run _ _ _ _ _ _ _ _ _ _ P Q) as [dp [R B]].
  eexists;eexists;split;[apply seq_run with(y:=Cell x x);[eapply op_external;[reflexivity|exact Cp|reflexivity]|exact R]|lia].
Qed.
