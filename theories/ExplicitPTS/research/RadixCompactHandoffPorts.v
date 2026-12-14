From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPositiveErase RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive gate:Set:=Check|Rows|Frame|Scope|Syntax|Relocate|Annotate|Index|Records|Prepare|Requests.
Definition gates:=[Check;Rows;Frame;Scope;Syntax;Relocate;Annotate;Index;Records;Prepare;Requests].
Inductive shared:Set:=Ready|Context|Continue|Visit|Returned|NativeReady|Gate(k:gate)
 |Enter|Ordinary|JobNil|WordNil|Emitted|Carry|Private|Jobs|Finish.
Inductive local:Set:=Unseal|Wake|AfterMove|OpenCarry|OpenPrivate|OpenOrdinary|Publish.
Inductive label:Set:=Existing(s:shared)|Fresh(k:local)|GC(k:RadixPositiveErase.op).
Definition pos k:=match k with
 |Existing Ready|Existing Returned|Existing NativeReady|Existing JobNil|Existing WordNil
 |Existing Emitted|Existing Carry|Existing Private|Existing Jobs|Fresh Unseal|Fresh OpenOrdinary=>true
 |GC s=>RadixPositiveErase.polarity s|_=>false end.
Definition aux k:=match k with
 |Existing Ready|Existing Ordinary|Existing Emitted|Existing Finish=>3
 |Existing Context|Fresh Wake=>6|Existing Continue|Existing Enter|Fresh OpenPrivate=>7
 |Existing Visit|Existing Returned|Existing NativeReady|Existing(Gate _)|Existing Jobs=>1
 |Existing Carry|Fresh AfterMove=>5|Existing Private|Fresh Unseal=>8
 |Fresh OpenCarry=>3|Fresh OpenOrdinary=>14|Fresh Publish=>2
 |GC s=>RadixPositiveErase.arity s|_=>0 end.
Definition s {A:Set} k(xs:list(term label A)):=node(Existing k)xs.
Definition c {A:Set} k(xs:list(term label A)):=node(Fresh k)xs.
Definition gc:=GC.
Definition v:=@var label nat.
Definition stack {A:Set}(o:term label A):=fold_right(fun g t=>s(Gate g)[t])o gates.
Definition collect {A:Set}xs(o:term label A):=RadixPositiveErase.batch gc xs o.
(** Open the suspended source once. Its three joint lookup tries enter the
    request consumer, and its original program and tokens stay on Finish. *)
Definition dispatch:=collect[v 0;v 1;v 6;v 7;v 8]
 (c Wake[v 2;s Ordinary[v 3;v 4;v 5];v 11;v 9;v 10;s Finish[v 12;v 13;v 14]]).
Definition activate:=equation(s NativeReady[v 0])
 (stack(s Enter[v 1;v 2;v 3;v 4;s JobNil[];s WordNil[];v 5])).
(** Each remaining private lookup table is positive. Open its negative
    three-port Ordinary wrapper before giving the tables to the eraser. *)
Definition retire:=collect[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 9;v 10;v 11;v 14;v 15;v 16]
 (c Publish[v 12;v 13]).
Definition table x y:option(graph label nat):=match x,y with
 |Existing Ready,Existing Context=>Some(equation(c Unseal(map v(seq 0 8)))(v 8))
 |Fresh Unseal,Existing Continue=>Some dispatch
 |GC RadixPositiveErase.Done,Fresh Wake=>Some(equation(v 0)(s Visit[c AfterMove[v 1;v 2;v 3;v 4;v 5]]))
 |Existing Returned,Fresh AfterMove=>Some activate
 |Existing Emitted,Existing Finish=>Some(equation(v 2)(c OpenCarry[v 0;v 1;s Finish[v 3;v 4;v 5]]))
 |Existing Carry,Fresh OpenCarry=>Some(equation(v 0)(c OpenPrivate[v 5;v 6;v 1;v 2;v 3;v 4;v 7]))
 |Existing Private,Fresh OpenPrivate=>Some(equation(c OpenOrdinary[v 0;v 1;v 2;v 4;v 5;v 6;v 7;v 9;v 10;v 11;v 12;v 13;v 8;v 14])(v 3))
 |Fresh OpenOrdinary,Existing Ordinary=>Some retire
 |GC RadixPositiveErase.Done,Fresh Publish=>Some(equation(s Jobs[v 0])(v 1))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?24)end.
Lemma legal p n:checked p n=true.
Proof. destruct p as[p|p|p],n as[n|n|n];destruct p,n;try destruct k;try destruct k0;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 24.
Proof. intros p n g E;pose proof(legal p n)as H;unfold checked in H;rewrite E in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L R] V] B] Ar] Size];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
