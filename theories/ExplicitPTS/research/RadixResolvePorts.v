From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixChoiceLookup RadixChoiceWords RadixVerdictWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive request:Set:=Nil|Guard(b:bool)|Applied(closed:bool).
Inductive output:Set:=PNil|PairCell|GuardRoot|WindowRoot.
Inductive alphabet:Set:=Mem|Field|Key.
Inductive cmd:Set:=Next|Prefix|Built|Flow|Task|MakeGuard(b:bool)|GuardBack(b:bool)|Made|Guarded
 |Copy(x y:alphabet)|CopyBack(x y:alphabet)(b:bool)|Twins|Cast|CastBack(b:bool)|Casted
 |BodyCopy(b:bool)|MarkerCopy(b:bool)|MarkerResult(b:bool)|DroppedID(b:bool)|DroppedLength(b:bool)|OpenTask(b:bool)
 |Classes(b:bool)|LeftRoot(b:bool)|TargetField(b:bool)|RightRoot(b:bool)|Resume(b:bool).
Inductive label:Set:=Old(s:RadixChoiceLookup.label)|In(s:request)|Out(s:output)|C(s:cmd).
Definition pos k:=match k with Old s=>RadixChoiceLookup.pos s|In _|Out _|C Built|C Flow|C Task|C Made|C Twins|C Casted=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixChoiceLookup.aux s|In Nil|Out PNil=>0|In(Guard _)|Out GuardRoot=>1|In(Applied _)=>4
 |Out PairCell=>3|Out WindowRoot=>2|C Next=>5|C Prefix=>3|C Built=>5|C Flow=>3|C Task=>3
 |C(MakeGuard _)|C(GuardBack _)|C(Copy _ _)|C(CopyBack _ _ _)|C Cast|C(CastBack _)|C Casted=>1
 |C Made=>3|C Guarded=>5|C Twins=>2|C(BodyCopy _)=>4|C(MarkerCopy _)=>5|C(MarkerResult _)=>3|C(DroppedID _)=>6
 |C(DroppedLength _)=>5|C(OpenTask _)=>4|C(Classes _)=>6|C(LeftRoot _)=>4|C(TargetField _)=>6|C(RightRoot _)=>3|C(Resume _)=>5 end.
Definition inp {A:Set}s(xs:list(term label A)):=node(In s)xs.
Definition out {A:Set}s(xs:list(term label A)):=node(Out s)xs.
Definition c {A:Set}s(xs:list(term label A)):=node(C s)xs.
Definition mem h:=Old(RadixChoiceLookup.Old(RadixChoicePorts.Mem(RadixRAMTrie.hd h))).
Definition raw h:=Old(RadixChoiceLookup.Old(RadixChoicePorts.Raw h)).
Definition digit k b:=match k with Mem=>mem(Digit b)|Field=>raw(RadixChoicePorts.Bit RadixChoicePorts.Field b)|Key=>raw(RadixChoicePorts.Bit RadixChoicePorts.KeyWord b)end.
Definition end_ k:=match k with Mem=>mem E|Field=>raw(RadixChoicePorts.End RadixChoicePorts.Field)|Key=>raw(RadixChoicePorts.End RadixChoicePorts.KeyWord)end.
Definition v:=@var label nat.
Definition go {A:Set} rs l r marker gauge(o:term label A):=equation rs(c Next[l;r;marker;gauge;o]).
Definition ask {A:Set} kw owner l r(o:term label A):=equation(node(raw RadixChoicePorts.Key)[kw])(node(Old(RadixChoiceLookup.C RadixChoiceLookup.Select))[owner;l;r;o]).
Definition drop {A:Set} x(o:term label A):=equation x(node(Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Drop)))[o]).
Definition oldtag s:=match s with RadixChoiceLookup.C(RadixChoiceLookup.Answer b)=>Some(inl b)
 |RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Dropped)=>Some(inr None)
 |RadixChoiceLookup.Old(RadixChoicePorts.Mem t)=>option_map(fun h=>inr(Some h))(RadixChoicePorts.mem_head t)|_=>None end.
Definition word_table (h:NetWords.head) n:option(graph label nat):=match h,n with
 |E,Copy x y=>Some(equation(c Twins[node(end_ x)[];node(end_ y)[]])(v 0))
 |Digit a,Copy x y=>Some(equation(v 0)(c(Copy x y)[c(CopyBack x y a)[v 1]]))
 |E,Cast=>Some(equation(c Casted[node(end_ Field)[]])(v 0))
 |Digit a,Cast=>Some(equation(v 0)(c Cast[c(CastBack a)[v 1]]))
 |E,MakeGuard _=>Some(equation(c Made[node(mem E)[];node(mem E)[];node(mem E)[]])(v 0))
 |Digit _,MakeGuard b=>Some(equation(v 0)(c(MakeGuard true)[c(GuardBack b)[v 1]]))
 |_,_=>None end.
Definition next_table p:graph label nat:=match p with
 |Nil=>equation(c Built[out PNil[];v 0;v 1;v 2;v 3])(v 4)
 |Guard b=>equation(v 4)(c(MakeGuard b)[c Guarded[v 0;v 1;v 2;v 3;v 5]])
 |Applied b=>equation(v 0)(c(Copy Field Field)[c(BodyCopy b)[v 6;v 4;v 5;c Task[v 1;v 2;c Flow[v 3;v 7;v 8]]]]) end.
Definition earlier p n:option(graph label nat):=match p,n with
 |inr(Some h),_=>word_table h n
 |inl hit,MarkerResult b=>Some(drop(v 2)(c(DroppedID(b || negb hit))[v 3;v 0;v 1;v 4;v 5;v 6]))
 |inr None,DroppedID pass=>Some(drop(v 0)(c(DroppedLength pass)[v 1;v 2;v 3;v 4;v 5]))
 |inr None,DroppedLength pass=>Some(equation(v 4)(c(OpenTask pass)[v 0;v 1;v 2;v 3]))
 |inl _,LeftRoot pass=>Some(equation(v 4)(c Cast[c(TargetField pass)[v 5;v 0;v 1;out WindowRoot[v 2;v 3];v 6;v 7]]))
 |inl _,RightRoot pass=>Some(equation(v 6)(c(Resume pass)[v 0;v 1;v 5;v 4;out WindowRoot[v 2;v 3]]))
 |_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with
 |Built,Prefix=>Some(equation(c Built[out PairCell[v 5;v 6;v 0];v 1;v 2;v 3;v 4])(v 7))
 |Made,GuardBack b=>Some(equation(c Made[node(mem(Digit false))[v 0];node(mem(Digit false))[v 1];node(mem(Digit(negb b)))[v 2]])(v 3))
 |Made,Guarded=>Some(go(v 3)(v 4)(v 5)(v 6)(v 0)(c Prefix[out GuardRoot[v 1];out GuardRoot[v 2];v 7]))
 |Twins,CopyBack x y b=>Some(equation(c Twins[node(digit x b)[v 0];node(digit y b)[v 1]])(v 2))
 |Casted,CastBack b=>Some(equation(c Casted[node(digit Field b)[v 0]])(v 1))
 |Twins,BodyCopy b=>Some(equation(v 2)(c(Copy Mem Key)[c(MarkerCopy b)[v 0;v 1;v 3;v 4;v 5]]))
 |Twins,MarkerCopy b=>Some(ask(v 1)(v 2)(v 4)(v 5)(c(MarkerResult b)[v 0;v 3;v 6]))
 |Task,OpenTask pass=>Some(equation(v 1)(c(Copy Key Key)[c(Classes pass)[v 6;v 0;v 3;v 4;v 5;v 2]]))
 |Twins,Classes pass=>Some(ask(v 0)(v 2)(v 4)(v 5)(c(LeftRoot pass)[v 3;v 1;v 6;v 7]))
 |Casted,TargetField pass=>Some(ask(v 1)(v 0)(v 2)(v 3)(c(RightRoot pass)[v 4;v 5;v 6]))
 |Flow,Resume pass=>Some(go(inp(Guard pass)[v 0])(v 3)(v 4)(v 5)(v 1)(c Prefix[v 6;v 7;v 2]))
 |_,_=>None end.
Definition table(p n:label):=match p,n with Old x,Old y=>option_map(place Old)(RadixChoiceLookup.table x y)
 |In x,C Next=>Some(next_table x)|Old x,C y=>match oldtag x with Some t=>earlier t y|_=>None end
 |C x,C y=>own x y|_,_=>None end.
Lemma original p n:table(Old p)(Old n)=option_map(place Old)(RadixChoiceLookup.table p n). Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?12)end.
Ltac cases:=repeat match goal with t:bool|-_=>destruct t|t:alphabet|-_=>destruct t end;reflexivity.
Lemma next_ok p:checked(In p)(C Next)(Some(next_table p))=true. Proof. destruct p;cases. Qed.
Lemma own_ok p n:checked(C p)(C n)(own p n)=true. Proof. destruct p,n;try reflexivity;cases. Qed.
Definition oldlabel t:=match t with inl b=>Old(RadixChoiceLookup.C(RadixChoiceLookup.Answer b))|inr None=>Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Dropped))|inr(Some h)=>mem h end.
Lemma old_exact s t:oldtag s=Some t->oldlabel t=Old s.
Proof. destruct s as[[x|x|x]|x];try discriminate;unfold oldtag;[destruct(RadixChoicePorts.mem_head x)as[h|]eqn:E;try discriminate;intros H;injection H as <-;now rewrite(RadixChoicePorts.mem_exact _ E)|destruct x;try discriminate;intros H;now injection H as <-|destruct x;try discriminate;intros H;now injection H as <-]. Qed.
Lemma earlier_ok t n:checked(oldlabel t)(C n)(earlier t n)=true.
Proof. destruct t as[b|[h|]];[destruct n;try reflexivity;cases|destruct h,n;try reflexivity;cases|destruct n;try reflexivity;cases]. Qed.
Lemma certify p n h:checked p n(Some h)=true->pos p=true /\pos n=false /\Permutation.Permutation(free_names h)(seq 0(aux p+aux n)) /\bound_linear h /\graph_arity aux h=true /\size h<=12.
Proof. unfold checked;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le;intros[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p|p|p][n|n|n|n]h E;try discriminate.
 - rewrite original in E;destruct(RadixChoiceLookup.table p n)as[z|]eqn:R;try discriminate;injection E as <-;exact(@embedded _ _ Old RadixChoiceLookup.pos pos RadixChoiceLookup.aux aux RadixChoiceLookup.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixChoiceLookup.signature R).
 - change(match oldtag p with Some t=>earlier t n|None=>None end=Some h)in E;destruct(oldtag p)as[t|]eqn:T;try discriminate;pose proof(earlier_ok t n)as H;rewrite E in H;rewrite <-(old_exact _ T);apply certify,H.
 - destruct n;try discriminate;injection E as <-;apply certify,next_ok.
 - pose proof(own_ok p n)as H;change(own p n=Some h)in E;rewrite E in H;apply certify,H. Qed.
Print Assumptions signature.
