From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixResolveRun RadixChoiceBuild RadixPortUnion.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Resources|Advance|Ledger|First|Second|Converted|Begin|Shelf|Return|Indexed|Next.
Inductive label:Set:=K(s:RadixResolvePorts.label)|C(s:cmd).
Definition pos k:=match k with K s=>RadixResolvePorts.pos s|C Resources|C Ledger|C Shelf|C Indexed=>true|_=>false end.
Definition aux k:=match k with K s=>RadixResolvePorts.aux s|C Resources=>14|C Advance|C Next=>0|C Ledger|C Shelf=>13|C First|C Return=>1|C Second=>2|C Converted|C Begin=>3|C Indexed=>5 end.
Definition c {A:Set}s(xs:list(term label A)):=node(C s)xs.
Definition res s:=K s.
Definition choice s:=K(RadixResolvePorts.Old(RadixChoiceLookup.Old s)).
Definition cc {A:Set}s(xs:list(term label A)):=node(choice(RadixChoicePorts.C s))xs.
Definition rc {A:Set}s(xs:list(term label A)):=node(K(RadixResolvePorts.C s))xs.
Definition v:=@var label nat.
Definition empty {A:Set}:term label A:=node(choice(RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.Nil)))[].
Definition own p n:option(graph label nat):=match p,n with
 |Resources,Advance=>Some(equation(v 7)(cc(RadixChoicePorts.Advance false)[c First[c Ledger[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 8;v 9;v 10;v 11;v 12;v 13]]]))
 |Ledger,Begin=>Some(equation(v 5)(cc RadixChoicePorts.Owners[v 13;v 14;empty;empty;c Return[c Shelf[v 0;v 1;v 2;v 3;v 4;v 6;v 7;v 8;v 9;v 10;v 11;v 12;v 15]]]))
 |_,_=>None end.
Definition more p n:option(graph label nat):=match p,n with
 |RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Twins)),First=>
   Some(equation(v 0)(cc(RadixChoicePorts.Advance false)[c Second[v 1;v 2]]))
 |RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Twins)),Second=>
   Some(equation(v 1)(rc RadixResolvePorts.Cast[c Converted[v 0;v 2;v 3]]))
 |RadixResolvePorts.C RadixResolvePorts.Casted,Converted=>Some(equation(v 3)(c Begin[v 1;v 0;v 2]))
 |RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Done)),Return=>
   Some(equation(c Indexed[v 0;v 1;v 2;v 3;v 4])(c Next[]))
 |_,_=>None end.
Definition table(p n:label):=match p,n with K x,K y=>option_map(place K)(RadixResolvePorts.table x y)|K x,C n=>more x n|C p,C n=>own p n|_,_=>None end.
Lemma original p n:table(K p)(K n)=option_map(place K)(RadixResolvePorts.table p n). Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?12)end.
Lemma own_ok p n:checked(C p)(C n)(own p n)=true. Proof. destruct p,n;reflexivity. Qed.
Lemma extra_ok p n:checked(K p)(C n)(more p n)=true.
Proof. destruct p as[[[d|t|c]|c]|d|d|c];try reflexivity;destruct c,n;reflexivity. Qed.
Lemma certify p n h:checked p n(Some h)=true->pos p=true /\pos n=false /\Permutation.Permutation(free_names h)(seq 0(aux p+aux n)) /\bound_linear h /\graph_arity aux h=true /\size h<=12.
Proof. unfold checked;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le;intros[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p][n|n]h E;try discriminate.
 - rewrite original in E;destruct(RadixResolvePorts.table p n)as[z|]eqn:R;try discriminate;injection E as <-;exact(@embedded _ _ K RadixResolvePorts.pos pos RadixResolvePorts.aux aux RadixResolvePorts.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixResolvePorts.signature R).
 - pose proof(extra_ok p n)as H;change(more p n=Some h)in E;rewrite E in H;now apply certify.
 - pose proof(own_ok p n)as H;change(own p n=Some h)in E;rewrite E in H;now apply certify. Qed.
Print Assumptions signature.
