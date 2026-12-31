From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive shared:Set:=Indexed|Next|Shelf|Row|Stored|Park|Saved|KeyEnd|KeyBit(b:bool)|MemEnd|MemBit(b:bool)|GarbagePair.
Inductive ctrl:Set:=OpenShelf|Extract|ReadKey|Got|Push(b:bool)|BindKey|OpenStored|HoldPark|HoldSaved|Primed|Begin|Past|Front|Resume|Continue.
Inductive label:Set:=S(s:shared)|C(c:ctrl).
Definition pos k:=match k with S Next|S Park|S Saved=>false|S _=>true|C Got|C HoldPark|C HoldSaved|C Primed|C Past|C Front|C Resume=>true|_=>false end.
Definition aux k:=match k with S Indexed=>5|S Next|S KeyEnd|S MemEnd=>0|S Shelf=>13|S Stored=>10|S Row|S Park|S Saved=>3|S(KeyBit _)|S(MemBit _)=>1
 |C OpenShelf=>4|C Extract=>6|C ReadKey|C Got|C(Push _)=>1|C BindKey=>6|C OpenStored=>6|C HoldPark=>5|C HoldSaved=>7|C Primed=>8|C Begin=>0|S GarbagePair=>2|C Past=>4|C Front=>4|C Resume=>4|C Continue=>7 end.
Definition s {A:Set} x(xs:list(term label A)):=node(S x)xs.
Definition c {A:Set} x(xs:list(term label A)):=node(C x)xs.
Definition pair {A:Set}(x y:term label A):=s GarbagePair[x;y].
Definition v:=@var label nat.
(* Shelf holds program, package, both gauges, original count, token count,
   capacity, operand stream, the marker row, low/high bounds, source, zero.
   The four incoming fields are the final counters and two directory tries. *)
Definition table(p n:label):option(graph label nat):=match p,n with
 |S Indexed,S Next=>Some(equation(v 4)(c OpenShelf[v 0;v 1;v 2;v 3]))
 |S Shelf,C OpenShelf=>Some(equation(v 8)(c Extract[c Front[v 0;v 2;v 3;v 7];v 11;v 15;v 16;v 12;
   pair(v 1)(pair(v 4)(pair(v 5)(pair(v 6)(pair(v 9)(pair(v 10)(pair(v 13)(v 14)))))))]))
 |S Row,C Extract=>Some(equation(v 0)(c ReadKey[c BindKey[v 3;v 4;v 5;v 6;v 7;pair(v 1)(pair(v 2)(v 8))]]))
 |S KeyEnd,C ReadKey=>Some(equation(c Got[s MemEnd[]])(v 0))
 |S(KeyBit b),C ReadKey=>Some(equation(v 0)(c ReadKey[c(Push b)[v 1]]))
 |C Got,C(Push b)=>Some(equation(c Got[s(MemBit b)[v 0]])(v 1))
 |C Got,C BindKey=>Some(equation(v 2)(c OpenStored[v 1;v 3;v 4;v 5;v 0;v 6]))
 |S Stored,C OpenStored=>Some(equation(c HoldPark[v 0;v 2;c Past[v 11;v 12;v 13;v 14];v 10;
   pair(v 1)(pair(v 3)(pair(v 4)(pair(v 5)(pair(v 6)(pair(v 7)(pair(v 8)(v 15)))))))])(v 9))
 |C HoldPark,S Park=>Some(equation(c HoldSaved[v 0;v 1;v 2;v 3;v 4;v 5;v 6])(v 7))
 |C HoldSaved,S Saved=>Some(equation(c Primed[v 6;v 5;v 0;v 1;v 7;v 2;v 3;c Resume[v 4;v 8;v 9;s MemEnd[]]])(c Begin[]))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some h=>pos p&&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?20)end.
Lemma local p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];destruct p,n;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n h E;pose proof(local p n)as H;unfold checked in H;rewrite E in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[P N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
