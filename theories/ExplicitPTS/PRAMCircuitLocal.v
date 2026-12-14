From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit PRAMProgram PRAMCircuitRules.
Import ListNotations.
Definition codes:=[identity;copy;drop;first;second;broadcast;literal;map_lanes Normalize;map_lanes Halve;map_lanes SelectValue;map_lanes BlankZero;
 map_lanes(Arithmetic Plus);map_lanes(Arithmetic Minus);map_lanes(Arithmetic Times);map_lanes(Arithmetic Smaller);map_lanes(Arithmetic Same);
 map_lanes(Arithmetic PRAMProgram.Bit);zip;fetch;write;lanes;join_banks;split_bank;count;first_input;sequence;parallel].
Definition labels:=map at_code codes++[at_pair C;after_value;first_value;second_value;receive One 1;receive Two 2].
Lemma finite c p:rule c=Some p->In c labels.
Proof. unfold labels;rewrite in_app_iff;destruct c as [o|h| | | |o n].
 - intros _;left;apply in_map;destruct o;try match goal with f:local_map|-_=>destruct f end;try match goal with a:PRAMProgram.arithmetic|-_=>destruct a end;cbn [codes In];tauto.
 - destruct h;cbn [rule];intro R;try discriminate;right;cbn;tauto.
 - right;cbn;tauto.
 - right;cbn;tauto.
 - right;cbn;tauto.
 - destruct o;destruct n as [|[|[|j]]];cbn [rule];intro R;try discriminate;right;cbn;tauto.
Qed.
Definition returning m:=match m with Return _=>true|_=>false end.
(** A parallel fork can have two independent active redexes. Its parent
    waits on the left return wire while the right computation advances. *)
Inductive resolved:NetCircuit.machine->NetCircuit.machine->nat->Prop:=
 |passive m:round m=(m,0)->resolved m m 0
 |begin_rule p x n:applies(at_code(symbol p))(code_args p++[data x])n->resolved(Begin p x)n 1
 |unpack_rule p q x y n:applies(at_pair C)[data x;data y;program p;program q]n->resolved(Unpack p q(Cell x y)) n 1
 |received o xs n:applies(receive o(List.length xs))(map data xs)n->resolved(External o(Done xs))n 1
 |inside o t u w:(forall xs,t<>Done xs)->NetControl.tick t=(u,w)->resolved(External o t)(External o u)w
 |after_done p t n:applies after_value[data t;program p]n->resolved(After p(Return t))n 1
 |after_run p m n w:returning m=false->resolved m n w->resolved(After p m)(After p n)w
 |parallel_run l r a b u v:returning l=false->resolved l a u->resolved r b v->resolved(Forked l r)(Forked a b)(u+v)
 |parallel_done t r u v n:resolved r u v->applies first_value[data t;subnet u]n->resolved(Forked(Return t)r)n(S v)
 |joined a b n:applies second_value[data b;data a]n->resolved(GotLeft a(Return b))n 1
 |join_run t m n w:returning m=false->resolved m n w->resolved(GotLeft t m)(GotLeft t n)w.
Lemma round_exact m:resolved m (fst(round m))(snd(round m)).
Proof.
 induction m as [x|p x|o t|p m IH|p q x|l L r R|t m IH].
 - apply passive;reflexivity.
 - destruct p as [g|a b|a b];[destruct g| | ];apply begin_rule,begins.
 - destruct t as [xs| | | | ].
   1:{ cbn [round];destruct(pack o xs)as [z|]eqn:C;cbn [fst snd];[apply received;now apply reply|apply passive;cbn [round];now rewrite C]. }
   all: cbn [round];match goal with |-context [NetControl.tick ?x]=>destruct(NetControl.tick x)as [r v]eqn:T end;
     cbn [fst snd];apply inside;[discriminate|exact T].
 - destruct m;[apply after_done,resumes|..].
   all:match goal with |-resolved (After _ ?x) _ _=>destruct(round x)as [n w]eqn:T;
    change (resolved (After p x) (fst(let '(t,k):=round x in(After p t,k)))(snd(let '(t,k):=round x in(After p t,k))));
    rewrite T;apply after_run;[reflexivity|exact IH] end.
 - destruct x;try solve[apply passive;reflexivity];apply unpack_rule,opens.
 - destruct(round r)as [b v]eqn:T;destruct l.
   1:{ cbn [round];rewrite T;apply parallel_done with(u:=b);[exact R|];pose proof(left_arrives x r)as P;cbn [round]in P;rewrite T in P;exact P. }
   all:match type of L with resolved ?x _ _=>destruct(round x)as [a u]eqn:F;
     change (resolved (Forked x r)
      (fst(let '(b,v):=round r in let '(a,u):=round x in(Forked a b,u+v)))
      (snd(let '(b,v):=round r in let '(a,u):=round x in(Forked a b,u+v))));
     rewrite T,F;apply parallel_run;[reflexivity|exact L|exact R] end.
 - destruct m;[apply joined,right_arrives|..].
   all:match type of IH with resolved ?x _ _=>destruct(round x)as [n w]eqn:T;
    change (resolved (GotLeft t x)(fst(let '(u,k):=round x in(GotLeft t u,k)))(snd(let '(u,k):=round x in(GotLeft t u,k))));
    rewrite T;apply join_run;[reflexivity|exact IH] end.
Qed.
Inductive trace:NetCircuit.machine->nat->nat->tree->Prop:=
 |finish x:trace(Return x)0 0 x
 |contract m n v d w t:resolved m n v->trace n d w t->trace m(S d)(v+w)t.
Theorem execution m d v t:NetCircuit.runs m d v t->trace m d v t.
Proof. induction 1;[constructor|eapply contract;[pose proof(round_exact m)as T;rewrite H0 in T;exact T|exact IHruns]]. Qed.
