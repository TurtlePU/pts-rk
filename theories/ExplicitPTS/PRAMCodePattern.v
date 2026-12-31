From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetBatch NetControl NetCircuit PRAMProgram PRAMSourceTape PRAMPatternRules.
Import ListNotations.
Definition gate_id g:=match g with Identity=>0|Copy=>1|Drop=>2|Left=>3|Right=>4|BroadcastWord _=>5|Literal _=>6
 |MapOp Normalize=>7|MapOp Halve=>8|MapOp SelectValue=>9|MapOp BlankZero=>10|MapOp(Arithmetic o)=>11+arithmetic_tag o
 |PairLanes=>17|Fetch=>18|Write=>19|LaneNumbers=>20|CombineBanks=>21|ExposeBank=>22|CountInput=>23|FirstInput=>24 end.
Definition atom n xs:=Leaf(packed n xs).
Fixpoint encode p:=match p with Seq a b=>Cell(encode a)(encode b)|Par a b=>Fork(encode a)(encode b)
 |Op g=>atom(gate_id g)(match g with BroadcastWord bs|Literal bs=>[stream bs]|_=>[]end) end.
Definition fan_node a b:=Cell(encode(Op Copy))(Fork a b).
Lemma fan_value p q:encode(fan p q)=fan_node(encode p)(encode q).
Proof. reflexivity. Qed.
Lemma atom_concrete n xs:Forall copyable xs->copyable(atom n xs).
Proof. intro F;constructor;constructor;[induction n;cbn;auto using copyable|induction F;cbn;auto using copyable]. Qed.
Lemma code_concrete p:copyable(encode p).
Proof. induction p;cbn [encode];[apply atom_concrete;destruct g;repeat constructor;apply stream_size|now constructor|now constructor]. Qed.
Lemma code_plug p env:plug env(encode p)=encode p. Proof. apply closed_plug,code_concrete. Qed.
Lemma code_wires p:wires(encode p)=[]. Proof. apply closed_wires,code_concrete. Qed.
Inductive fragment:=hole(i:nat)|fixed(p:code)|serial(a b:fragment)|both(a b:fragment).
Fixpoint build f (args:list tree):=match f with hole i=>nth i args Nil|fixed p=>encode p|serial a b=>Cell(build a args)(build b args)
 |both a b=>Fork(build a args)(build b args)end.
Fixpoint apply_code f (args:list code):=match f with hole i=>nth i args(Op Drop)|fixed p=>p|serial a b=>Seq(apply_code a args)(apply_code b args)
 |both a b=>Par(apply_code a args)(apply_code b args)end.
Fixpoint variables f:=match f with hole i=>[i]|fixed _=>[]|serial a b|both a b=>variables a++variables b end.
Lemma build_plug f:forall args env,plug env(build f args)=build f(map(plug env)args).
Proof. induction f;intros;cbn [build plug];[revert i;induction args;intros [];cbn;auto|apply code_plug|now rewrite IHf1,IHf2|now rewrite IHf1,IHf2]. Qed.
Lemma image f:forall args,Forall(fun i=>i<List.length args)(variables f)->build f(map encode args)=encode(apply_code f args).
Proof. induction f;intros args C;cbn [build apply_code encode];[assert(L:i<List.length args)by(inversion C;auto);clear C;revert i L;induction args;intros [] L;cbn in *;try lia;auto with arith|reflexivity| |].
 all:apply Forall_app in C as [A B];now rewrite IHf1,IHf2.
Qed.
