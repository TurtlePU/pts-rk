From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetNativeRules NetPortSymbols NetPortNative NetCircuitSymbols PRAMCircuitRules RAMPortGraph RAMPortInjection RAMPortBox.
Import ListNotations.
Set Universe Polymorphism.
Definition gate o:option(NetCircuit.output*task):=let a:=Wire 0 in let b:=Wire 1 in let local k:=Some(One,NetControl.Job k a []) in
 match o with identity|sequence|PRAMCircuitRules.parallel=>None|copy=>Some(Two,NetControl.Job(Local Dup)a[])
 |drop=>Some(One,Wait(Keep Nil)(NetControl.Job(Local Erase)a[]))|literal=>Some(One,Wait(Keep a)(NetControl.Job(Local Erase)b[]))
 |broadcast=>Some(One,NetControl.Job Broadcast b[a])|first=>local First|second=>local Second|map_lanes f=>local(MapLanes f)
 |zip=>local ZipBanks|fetch=>local FetchPair|write=>local WriteBank|lanes=>Some(One,NetControl.Job EnumerateBank a[Nil])
 |join_banks=>local JoinBanks|split_bank=>local OpenBank|count=>local CountBank|first_input=>local FirstBank end.
Definition value {A:Set}(x o:RAMPortGraph.term NetCircuitSymbols.symbol A):=equation(node Value[x])o.
Definition launch {A:Set}(p x o:RAMPortGraph.term NetCircuitSymbols.symbol A):=equation p(node Apply[x;o]).
Definition pair_node {A:Set}(a b:RAMPortGraph.term NetCircuitSymbols.symbol A):=node(Native(Data C))[a;b].
Definition start o:option(graph NetCircuitSymbols.symbol nat):=match o with identity=>Some(value(var 0)(var 1))
 |sequence=>Some(launch(var 0)(var 2)(node Then[var 1;var 3]))|PRAMCircuitRules.parallel=>Some(equation(var 2)(node Split[var 0;var 1;var 3]))
 |_=>match gate o with Some(k,t)=>Some(box Native(fun i=>i)t(node(Receive k)[var(S(code_ports o))]))|None=>None end end.
Definition table p n:option(graph NetCircuitSymbols.symbol nat):=match p,n with Native a,Native b=>option_map(place Native)(NetPortNative.table a b)
 |Code op,Apply=>start op|Native(Data C),Split=>Some(fresh(beside
 (launch(var(Some 2))(var(Some 0))(node JoinFirst[var None;var(Some 4)]))(launch(var(Some 3))(var(Some 1))(var None))))
 |Value,Then=>Some(launch(var 1)(var 0)(var 2))|Value,JoinFirst=>Some(equation(var 1)(node JoinSecond[var 0;var 2]))
 |Value,JoinSecond=>Some(value(pair_node(var 1)(var 0))(var 2))
 |Native(Reply NetPortSymbols.one),Receive One=>Some(value(var 0)(var 1))|Native(Reply NetPortSymbols.two),Receive Two=>Some(value(pair_node(var 0)(var 1))(var 2))|_,_=>None end.
Lemma internal p n:table(Native p)(Native n)=option_map(place Native)(NetPortNative.table p n). Proof. destruct p;try destruct h;try destruct n0;reflexivity. Qed.
Definition checked p n:=match table p n with None=>true|Some g=>NetCircuitSymbols.positive p&&negb(NetCircuitSymbols.positive n)&&conserved(free_names g)(seq 0(NetCircuitSymbols.aux p+NetCircuitSymbols.aux n))&&bound_ok g&&graph_arity NetCircuitSymbols.aux g&&(size g<=?30)end.
Lemma complete:forallb(fun p=>forallb(checked p)NetCircuitSymbols.names)NetCircuitSymbols.names=true. Proof. vm_compute;reflexivity. Qed.
Theorem signature:rules_well_formed NetCircuitSymbols.positive NetCircuitSymbols.aux table 30.
Proof. intros p n rhs T;pose proof(proj1(forallb_forall _ _)complete p(NetCircuitSymbols.finite p))as C;pose proof(proj1(forallb_forall _ _)C n(NetCircuitSymbols.finite n))as G;unfold checked in G;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in G;destruct G as [[[[[P N] F] B] A] H];repeat split;auto using conservation,internal_ok. Qed.
