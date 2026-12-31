From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetNativeRules NetPortSymbols NetPortNative NetCircuitSymbols NetCircuitPortTable PRAMCircuitRules RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortBox.
Import ListNotations.
Set Universe Polymorphism.
Definition code {A:Set}(f:nat->A):=NetCircuitSymbols.program(fun i=>var(f i)).
Definition data {A:Set}(f:nat->A):=datum(fun i=>var(f i)).
Definition native {A:Set}(f:nat->A)sh t(o:RAMPortGraph.term NetCircuitSymbols.symbol A):=match t with Done xs=>equation(node(Native(Reply(count_of(List.length xs))))(map(data f)xs))(node(Receive sh)[o])
 |_=>box Native f t(node(Receive sh)[o])end.
Lemma link_native {A:Set}(f:nat->A)sh t(o:RAMPortGraph.term NetCircuitSymbols.symbol A):equivalent(box Native f t(node(Receive sh)[o]))(native f sh t o).
Proof. destruct t;try apply same;eapply across;[apply forward_reply|];unfold native;assert(E:map(fun x=>rename Native(cell(fun i=>var(f i))x))xs=map(data f)xs)by(apply map_ext;intro x;exact(foreign(fun i=>@var NetPortSymbols.symbol A(f i))x));rewrite E;apply same. Qed.
Fixpoint machine {A:Set}(f:nat->A)(m:NetCircuit.machine)(o:RAMPortGraph.term NetCircuitSymbols.symbol A):graph NetCircuitSymbols.symbol A:=match m with
 |Return t=>NetCircuitPortTable.value(data f t)o|Begin p x=>NetCircuitPortTable.launch(code f p)(data f x)o|External sh t=>native f sh t o
 |After q u=>machine f u(node Then[code f q;o])|Unpack p q x=>equation(data f x)(node Split[code f p;code f q;o])
 |Forked l r=>fresh(beside(machine(fun i=>Some(f i))l(node JoinFirst[var None;raise o]))(machine(fun i=>Some(f i))r(var None)))
 |GotLeft x r=>machine f r(node JoinSecond[data f x;o])end.
Lemma data_raise {A:Set}(f:nat->A)x:raise(data f x)=data(fun i=>Some(f i))x. Proof. apply sub_data. Qed.
Lemma code_raise {A:Set}(f:nat->A)p:raise(code f p)=code(fun i=>Some(f i))p. Proof. apply sub_code. Qed.
Lemma cell_up {A:Set}(f:nat->A)x:rename Native(cell(fun i=>var(Some(f i)))x)=raise(data f x). Proof. now rewrite foreign,data_raise. Qed.
Lemma entered {A:Set}(f:nat->A)p x o:encounter NetCircuitSymbols.positive NetCircuitPortTable.table(code f p)(node Apply[data f x;o])=Some(machine f(fst(NetCircuit.round(Begin p x)))o).
Proof.
 destruct p as [g|p q|p q];[destruct g| | ];cbn [machine NetCircuit.round fst gate_job code NetCircuitSymbols.program PRAMCircuitRules.symbol encounter NetCircuitSymbols.positive NetCircuitPortTable.table NetCircuitPortTable.start NetCircuitPortTable.gate code_ports native];
 try reflexivity;cbn [option_map sub_graph sub_term map up load nth seq List.app NetCircuitPortTable.value NetCircuitPortTable.launch pair_node NetPortSymbols.count_of box body place rename NetPortNative.drawing NetPortNative.cell post_slots label];
 repeat rewrite cell_up;try reflexivity.
 all:unfold box,body;cbn [NetPortNative.drawing place rename NetPortNative.cell post_slots label map List.app];rewrite ?cell_up,?raised;cbn [sub_term map load nth List.app];try reflexivity.
Qed.
Lemma unpacked {A:Set}(f:nat->A)p q x y o:encounter NetCircuitSymbols.positive NetCircuitPortTable.table(data f(Cell x y))(node Split[code f p;code f q;o])=Some(machine f(Forked(Begin p x)(Begin q y))o).
Proof. cbn [machine data datum encounter NetCircuitSymbols.positive NetCircuitPortTable.table NetCircuitPortTable.launch option_map sub_graph sub_term map up load nth List.app];rewrite <-!data_raise,<-!code_raise;reflexivity. Qed.
Lemma absent {A:Set}(f:nat->A)x p q o:(forall l r,x<>Cell l r)->encounter NetCircuitSymbols.positive NetCircuitPortTable.table(data f x)(node Split[code f p;code f q;o])=None.
Proof. destruct x;intro H;try reflexivity;exfalso;eapply H;reflexivity. Qed.
Lemma received {A:Set}(f:nat->A)sh xs o:List.length xs<=2->encounter NetCircuitSymbols.positive NetCircuitPortTable.table(node(Native(Reply(count_of(List.length xs))))(map(data f)xs))(node(Receive sh)[o])=option_map(fun x=>NetCircuitPortTable.value(data f x)o)(NetCircuit.pack sh xs).
Proof. intros Len;destruct sh,xs as [|x [|y [|z more]]];cbn [List.length] in Len;try lia;reflexivity. Qed.
Lemma resumed {A:Set}(f:nat->A)p t o:encounter NetCircuitSymbols.positive NetCircuitPortTable.table(node Value[data f t])(node Then[code f p;o])=Some(machine f(Begin p t)o). Proof. reflexivity. Qed.
Lemma left_done {A:Set}(f:nat->A)t right o:encounter NetCircuitSymbols.positive NetCircuitPortTable.table(node Value[data f t])(node JoinFirst[right;o])=Some(equation right(node JoinSecond[data f t;o])). Proof. reflexivity. Qed.
Lemma joined {A:Set}(f:nat->A)x y o:encounter NetCircuitSymbols.positive NetCircuitPortTable.table(node Value[data f y])(node JoinSecond[data f x;o])=Some(machine f(Return(Cell x y))o). Proof. reflexivity. Qed.
