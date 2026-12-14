From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixChoicePorts RadixChoiceWords RadixChoiceIndex RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Select|OwnerCopied|GroupKey|GroupValue|Matched|BaseKey|BaseValue|BaseResult|Present|Answer(exact:bool).
Inductive label:Set:=Old(s:RadixChoicePorts.label)|C(s:cmd).
Definition pos k:=match k with Old s=>RadixChoicePorts.pos s|C(Answer _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixChoicePorts.aux s|C Select|C OwnerCopied|C GroupKey|C Matched=>4|C GroupValue|C BaseKey|C BaseResult=>3
 |C BaseValue=>2|C Present=>5|C(Answer _)=>4 end.
Definition c {A:Set}s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set}s(xs:list(term label A)):=node(Old(RadixChoicePorts.C s))xs.
Definition tr {A:Set}s(xs:list(term label A)):=node(Old(RadixChoicePorts.Mem(RadixRAMTrie.New s)))xs.
Definition stop {A:Set}:term label A:=node(Old(RadixChoicePorts.Mem(RadixRAMTrie.hd E)))[].
Definition v:=@var label nat.
Definition base {A:Set} addr left right(o:term label A):=equation addr(k RadixChoicePorts.Move[stop;c BaseKey[left;right;o]]).
Definition answer {A:Set} flag l r id len(o:term label A):=equation(c(Answer flag)[l;r;id;len])o.
Definition extra p n:option(graph label nat):=match p,n with
 |RadixChoicePorts.Raw RadixChoicePorts.Default,Select=>Some(base(v 0)(v 1)(v 2)(v 3))
 |RadixChoicePorts.Raw RadixChoicePorts.Key,Select=>Some(equation(v 1)(k(RadixChoicePorts.Advance false)[c OwnerCopied[v 0;v 2;v 3;v 4]]))
 |RadixChoicePorts.C RadixChoicePorts.Twins,OwnerCopied=>Some(equation(v 2)(k RadixChoicePorts.Move[v 1;c GroupKey[v 0;v 3;v 4;v 5]]))
 |RadixChoicePorts.C RadixChoicePorts.Moved,GroupKey=>Some(equation(v 3)(tr RadixRAMTrie.Read[v 0;c GroupValue[v 1;v 2;v 4]]))
 |RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.Reply),GroupValue=>Some(equation(v 1)(c Matched[v 2;v 3;v 0;v 4]))
 |RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.None_),Matched=>Some(base(v 0)(v 1)(v 2)(v 3))
 |RadixChoicePorts.Mem(RadixRAMTrie.New(RadixRAMTrie.Value _)),Matched=>Some(equation(v 2)(k RadixChoicePorts.Drop[c Present[v 3;v 4;v 0;v 1;v 5]]))
 |RadixChoicePorts.C RadixChoicePorts.Moved,BaseKey=>Some(equation(v 1)(tr RadixRAMTrie.Read[v 0;c BaseValue[v 2;v 3]]))
 |RadixChoicePorts.Mem(RadixRAMTrie.New RadixRAMTrie.Reply),BaseValue=>Some(equation(v 1)(c BaseResult[v 0;v 2;v 3]))
 |RadixChoicePorts.Mem(RadixRAMTrie.New(RadixRAMTrie.Value _)),BaseResult=>Some(answer false(v 2)(v 3)(v 0)(v 1)(v 4))
 |RadixChoicePorts.C RadixChoicePorts.Dropped,Present=>Some(answer true(v 0)(v 1)(v 2)(v 3)(v 4))|_,_=>None end.
Definition table(p n:label):=match p,n with Old x,Old y=>option_map(place Old)(RadixChoicePorts.table x y)|Old x,C y=>extra x y|_,_=>None end.
Lemma original p n:table(Old p)(Old n)=option_map(place Old)(RadixChoicePorts.table p n). Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?12)end.
Lemma checked_all p n:checked(Old p)(C n)(extra p n)=true.
Proof. destruct p as[p|[p|p]|p];try reflexivity;destruct p,n;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p][n|n]h E;try discriminate.
 - rewrite original in E;destruct(RadixChoicePorts.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   exact(@embedded _ _ Old RadixChoicePorts.pos pos RadixChoicePorts.aux aux RadixChoicePorts.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixChoicePorts.signature R).
 - pose proof(checked_all p n)as H;unfold checked in H;change(extra p n=Some h)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
