From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit PRAMProgram.
Import ListNotations.
(** Program literals occur at auxiliary ports, as bit chains. A meeting
    with a program head consumes its constructor and moves its operands
    without inspecting the subprogram or the bit chain. *)
Inductive op:=identity|copy|drop|first|second|broadcast|literal|map_lanes(f:local_map)|zip|fetch|write|lanes|join_banks|split_bank|count|first_input|sequence|parallel.
Definition symbol p:=match p with Seq _ _=>sequence|Par _ _=>parallel|Op g=>match g with
 |Identity=>identity|Copy=>copy|Drop=>drop|Left=>first|Right=>second|BroadcastWord _=>broadcast|Literal _=>literal
 |MapOp f=>map_lanes f|PairLanes=>zip|Fetch=>fetch|Write=>write|LaneNumbers=>lanes|CombineBanks=>join_banks|ExposeBank=>split_bank|CountInput=>count|FirstInput=>first_input end end.
Definition children p:=match p with Seq _ _|Par _ _=>2|Op(Literal _)|Op(BroadcastWord _)=>1|_=>0 end.
Inductive job:=dup|erase|fst_data|snd_data|broadcast_data|map_data(f:local_map)|zip_data|read_data|write_data|enumerate|combine|expose|length|first_lane.
Definition task_control j:=match j with dup=>Local Dup|erase=>Local Erase|fst_data=>First|snd_data=>Second|broadcast_data=>Broadcast
 |map_data f=>MapLanes f|zip_data=>ZipBanks|read_data=>FetchPair|write_data=>WriteBank|enumerate=>EnumerateBank|combine=>JoinBanks|expose=>OpenBank|length=>CountBank|first_lane=>FirstBank end.
Inductive wire:=data (x:tree)|program(p:code)|subnet(m:NetCircuit.machine)|subtask(t:NetControl.task).
Definition code_args p:=match p with Seq a b|Par a b=>[program a;program b]|Op(Literal xs)|Op(BroadcastWord xs)=>[data(stream xs)]|_=>[]end.
Inductive unary:=deliver|launch (o:NetCircuit.output)|primitive(j:job).
Inductive binary:=start|keep|waiting|pair_data|forked|got_left|primitive_at(j:job).
Inductive term:=wire_at(i:nat)|end_mark|one (c:unary)(x:term)|two (c:binary)(x y:term)|unpack(p q x:term).
Definition apply1 c v:=match c,v with deliver,data x=>Some(subnet(Return x))|launch o,subtask t=>Some(subnet(External o t))
 |primitive j,data x=>Some(subtask(Job(task_control j)x []))|_,_=>None end.
Definition apply2 c v w:=match c,v,w with start,program p,data x=>Some(subnet(Begin p x))|keep,data x,subtask t=>Some(subtask(Wait(Keep x)t))
 |waiting,program p,subnet m=>Some(subnet(After p m))|pair_data,data x,data y=>Some(data(Cell x y))
 |forked,subnet a,subnet b=>Some(subnet(Forked a b))|got_left,data x,subnet b=>Some(subnet(GotLeft x b))
 |primitive_at j,data x,data y=>Some(subtask(Job(task_control j)x [y]))|_,_,_=>None end.
Fixpoint install env t:=match t with wire_at i=>nth_error env i|end_mark=>Some(data Nil)
 |one c x=>match install env x with Some u=>apply1 c u|_=>None end
 |two c x y=>match install env x,install env y with Some u,Some v=>apply2 c u v|_,_=>None end
 |unpack p q x=>match install env p,install env q,install env x with Some(program a),Some(program b),Some(data y)=>Some(subnet(Unpack a b y))|_,_,_=>None end end.
Fixpoint boundary t:=match t with wire_at i=>[i]|end_mark=>[]|one _ x=>boundary x|two _ x y=>boundary x++boundary y
 |unpack a b c=>boundary a++boundary b++boundary c end.
Fixpoint nodes t:=match t with wire_at _=>0|end_mark=>1|one _ x=>S(nodes x)|two _ x y=>S(nodes x+nodes y)|unpack a b c=>S(nodes a+nodes b+nodes c)end.
Inductive meeting:=at_code(o:op)|at_pair(h:NetWords.head)|after_value|first_value|second_value|receive(o:NetCircuit.output)(arity:nat).
Definition ports c:=match c with at_code sequence|at_code parallel=>3|at_code literal|at_code broadcast=>2|at_code _=>1
 |at_pair h=>NetWords.arity h+2|receive _ n=>n|_=>2 end.
Definition rule c:=let a:=wire_at 0 in let b:=wire_at 1 in let d:=wire_at 2 in let e:=wire_at 3 in
 let cell j:=one(launch One)(one(primitive j)a) in match c with
 |at_code identity=>Some(one deliver a)|at_code copy=>Some(one(launch Two)(one(primitive dup)a))
 |at_code drop=>Some(one(launch One)(two keep end_mark (one(primitive erase)a)))
 |at_code first=>Some(cell fst_data)|at_code second=>Some(cell snd_data)
 |at_code broadcast=>Some(one(launch One)(two(primitive_at broadcast_data)b a))
 |at_code literal=>Some(one(launch One)(two keep a (one(primitive erase)b)))
 |at_code(map_lanes f)=>Some(cell(map_data f))|at_code zip=>Some(cell zip_data)|at_code fetch=>Some(cell read_data)|at_code write=>Some(cell write_data)
 |at_code lanes=>Some(one(launch One)(two(primitive_at enumerate)a end_mark))|at_code join_banks=>Some(cell combine)|at_code split_bank=>Some(cell expose)
 |at_code count=>Some(cell length)|at_code first_input=>Some(cell first_lane)
 |at_code sequence=>Some(two waiting b(two start a d))|at_code parallel=>Some(unpack a b d)
 |at_pair C=>Some(two forked(two start d a)(two start e b))
 |after_value=>Some(two start b a)|first_value=>Some(two got_left a b)|second_value=>Some(one deliver(two pair_data b a))
 |receive One 1=>Some(one deliver a)|receive Two 2=>Some(one deliver(two pair_data a b))|_=>None end.
Theorem linear_rules c t:rule c=Some t->Permutation(boundary t)(List.seq 0(ports c))/\nodes t<=4.
Proof.
 destruct c as [o|h| | | |o n];try destruct o;try destruct h;try destruct n as [|[|[|n]]];cbn [rule];intro R;try discriminate;inversion R;subst;clear R.
 all:split;[apply NoDup_Permutation|cbn;lia].
 all:try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
Definition applies c xs m:=exists t,rule c=Some t /\ install xs t=Some(subnet m).
Lemma begins p x:applies(at_code(symbol p))(code_args p++[data x])(fst(round(Begin p x))).
Proof. destruct p as [g| | ];[destruct g| | ];eexists;split;reflexivity. Qed.
Lemma opens p q x y:applies (at_pair C)[data x;data y;program p;program q](fst(round(Unpack p q (Cell x y)))).
Proof. eexists;split;reflexivity. Qed.
Lemma resumes q t:applies after_value [data t;program q](fst(round(After q(Return t)))).
Proof. eexists;split;reflexivity. Qed.
Lemma left_arrives t r:applies first_value [data t;subnet(fst(round r))](fst(round(Forked(Return t)r))).
Proof. cbn [round];destruct(round r);eexists;split;reflexivity. Qed.
Lemma right_arrives x y:applies second_value [data y;data x](fst(round(GotLeft x(Return y)))).
Proof. eexists;split;reflexivity. Qed.
Lemma reply o xs t:pack o xs=Some t->applies(receive o(List.length xs))(map data xs)(Return t).
Proof. destruct o;destruct xs as [|a[|b[|d tl]]];cbn;intro H;try discriminate;inversion H;eexists;split;reflexivity. Qed.
