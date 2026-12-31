From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMTrie RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive kind:Set:=Field|KeyWord.
Inductive data:Set:=Empty|Owner|Line|Stop|Default|Key|End(k:kind)|Bit(k:kind)(b:bool).
Inductive cmd:Set:=Owners|Drop|Dropped|DroppedFirst|DroppedSecond|Rows|FinishOwner|StepOwner|Advance(b:bool)|Back(b s:bool)|Twins
 |ClonedOwner|ClonedView|Move|Prepend(b:bool)|Moved|Length|Choose|AtKey|Rest|Stored(group:bool)|Clear(group:bool)
 |Clean1|Finish(group:bool)|Resume|Done.
Inductive label:Set:=Raw(d:data)|Mem(t:RadixRAMTrie.label)|C(s:cmd).
Definition pos k:=match k with Raw _=>true|Mem t=>RadixRAMTrie.pos t|C Dropped|C Twins|C Moved|C Rest|C Done=>true|_=>false end.
Definition aux k:=match k with Raw Empty|Raw Stop|Raw Default|Raw(End _)=>0|Raw Owner=>4|Raw Line=>3|Raw _=>1|Mem t=>RadixRAMTrie.aux t
 |C Owners=>5|C Drop|C(Advance _)|C(Back _ _)|C(Prepend _)|C Moved=>1|C Dropped=>0|C DroppedFirst=>8|C DroppedSecond=>7
 |C Rows=>6|C FinishOwner=>5|C StepOwner=>6|C Twins|C Move|C Resume=>2|C AtKey=>3|C ClonedOwner=>8|C ClonedView=>9|C Length=>6|C Choose=>5|C Rest=>5
 |C(Stored _)=>2|C(Clear _)=>3|C Clean1=>2|C(Finish _)=>3|C Done=>4 end.
Definition c {A:Set}s(xs:list(term label A)):=node(C s)xs.
Definition r {A:Set}d(xs:list(term label A)):=node(Raw d)xs.
Definition tr {A:Set}s(xs:list(term label A)):=node(Mem(RadixRAMTrie.New s))xs.
Definition end_ {A:Set}:term label A:=node(Mem(RadixRAMTrie.hd E))[].
Definition bit {A:Set} b(x:term label A):=node(Mem(RadixRAMTrie.hd(Digit b)))[x].
Definition v:=@var label nat.
Definition tag:=RadixBackendRecord.Small false false false false false false false.
Definition owner {A:Set} os i j base groups(o:term label A):=equation os(c Owners[i;j;base;groups;o]).
Definition lines {A:Set} rs i j base groups os(o:term label A):=equation rs(c Rows[i;j;base;groups;os;o]).
Definition resume {A:Set} flag(tree other rest:term label A):=equation rest(if flag:bool then c Resume[other;tree]else c Resume[tree;other]).
Definition raw p n:option(graph label nat):=match p,n with
 |Empty,Owners=>Some(equation(c Done[v 0;v 1;v 2;v 3])(v 4))
 |Owner,Owners=>Some(equation(v 0)(c Drop[c DroppedFirst[v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8]]))
 |End _,Drop=>Some(equation(c Dropped[])(v 0))|Bit _ _,Drop=>Some(equation(v 0)(c Drop[v 1]))
 |Stop,Rows=>Some(equation(v 0)(c(Advance true)[c FinishOwner[v 1;v 2;v 3;v 4;v 5]]))
 |Line,Rows=>Some(equation(v 3)(c(Advance false)[c ClonedOwner[v 0;v 1;v 2;v 4;v 5;v 6;v 7;v 8]]))
 |End Field,Advance _=>Some(equation(c Twins[r(End Field)[];end_])(v 0))
 |Bit Field b,Advance carry=>Some(equation(v 0)(c(Advance(andb b carry))[c(Back(xorb b carry)b)[v 1]]))
 |End _,Move=>Some(equation(c Moved[v 0])(v 1))|Bit _ b,Move=>Some(equation(v 0)(c Move[v 1;c(Prepend b)[v 2]]))
 |Default,Choose=>Some(equation(v 2)(tr RadixRAMTrie.Put[v 0;v 1;c(Stored false)[v 3;v 4]]))
 |Key,Choose=>Some(equation(v 0)(c Move[v 1;c AtKey[v 2;v 4;c(Stored true)[v 3;v 5]]]))
 |_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with
 |Dropped,DroppedFirst=>Some(equation(v 0)(c Drop[c DroppedSecond[v 1;v 2;v 3;v 4;v 5;v 6;v 7]]))
 |Dropped,DroppedSecond=>Some(lines(v 0)(v 2)(v 3)(v 4)(v 5)(v 1)(v 6))
 |Twins,Back a b=>Some(equation(c Twins[r(Bit Field a)[v 0];bit b(v 1)])(v 2))
 |Twins,FinishOwner=>Some(equation(v 1)(c Drop[c StepOwner[v 0;v 2;v 3;v 4;v 5;v 6]]))
 |Dropped,StepOwner=>Some(owner(v 4)(v 0)(v 1)(v 2)(v 3)(v 5))
 |Twins,ClonedOwner=>Some(equation(v 5)(c(Advance true)[c ClonedView[v 2;v 3;v 4;v 0;v 1;v 6;v 7;v 8;v 9]]))
 |Twins,ClonedView=>Some(equation(v 3)(c Move[end_;c Length[v 2;v 6;v 1;v 7;v 8;c Rest[v 4;v 9;v 5;v 0;v 10]]]))
 |Moved,Prepend b=>Some(equation(c Moved[bit b(v 0)])(v 1))
 |Moved,Length=>Some(equation(v 1)(c Choose[v 2;tr(RadixRAMTrie.Value tag)[v 3;v 0];v 4;v 5;v 6]))
 |Moved,AtKey=>Some(equation(v 2)(tr RadixRAMTrie.Put[v 0;v 1;v 3]))
 |Dropped,Clean1=>Some(equation(v 0)(c Drop[v 1]))
 |Dropped,Finish g=>Some(resume g(v 0)(v 1)(v 2))
 |Rest,Resume=>Some(lines(v 0)(v 2)(v 3)(v 5)(v 6)(v 1)(v 4))
 |_,_=>None end.
Definition mem_head s:=match s with RadixRAMTrie.Old(RadixBackendIndexed.Old(RadixBackendExtent.Old(RadixBackendRelocate.Old(RadixBackendSyntax.Old(RadixBackendScope.Old x)))))=>RadixBackendFrame.read_head x|_=>None end.
Lemma mem_exact x h:mem_head x=Some h->x=RadixRAMTrie.hd h.
Proof. destruct x as[[[[[[x|x]|x]|x]|x]|x]|x];try discriminate;intro E;unfold RadixRAMTrie.hd,RadixBackendIndexed.hd,RadixBackendExtent.hd,RadixBackendRelocate.hd,RadixBackendSyntax.hd,RadixBackendScope.hd;now rewrite(@RadixBackendFrame.known_data _ _ E). Qed.
Definition drop_head h:option(graph label nat):=match h with E=>Some(equation(c Dropped[])(v 0))|Digit _=>Some(equation(v 0)(c Drop[v 1]))|_=>None end.
Definition memory p n:option(graph label nat):=match n with
 |Drop=>match mem_head p with Some h=>drop_head h|_=>None end
 |Stored g=>match p with RadixRAMTrie.New RadixRAMTrie.Reply=>Some(equation(v 1)(c(Clear g)[v 0;v 2;v 3]))|_=>None end
 |Clear g=>match p with RadixRAMTrie.New RadixRAMTrie.None_=>Some(resume g(v 0)(v 1)(v 2))
 |RadixRAMTrie.New(RadixRAMTrie.Value _)=>Some(equation(v 0)(c Drop[c Clean1[v 1;c(Finish g)[v 2;v 3;v 4]]]))|_=>None end|_=>None end.
Definition table(p n:label):=match p,n with Mem x,Mem y=>option_map(place Mem)(RadixRAMTrie.table x y)
 |Raw x,C y=>raw x y|C x,C y=>own x y|Mem x,C y=>memory x y|_,_=>None end.
Lemma mem_table p n:table(Mem p)(Mem n)=option_map(place Mem)(RadixRAMTrie.table p n). Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?12)end.
Definition valid p n h:=pos p=true /\pos n=false /\Permutation.Permutation(free_names h)(seq 0(aux p+aux n)) /\bound_linear h /\graph_arity aux h=true /\size h<=12.
Lemma validated p n z h:checked p n z=true->z=Some h->valid p n h.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];unfold valid;repeat split;auto using conservation,internal_ok. Qed.
Ltac cases:=repeat match goal with t:bool|-_=>destruct t|t:kind|-_=>destruct t end;reflexivity.
Lemma raw_ok p n:checked(Raw p)(C n)(raw p n)=true. Proof. destruct p,n;try reflexivity;cases. Qed.
Lemma own_ok p n:checked(C p)(C n)(own p n)=true. Proof. destruct p,n;try reflexivity;cases. Qed.
Lemma mem_ok p n h:memory p n=Some h->valid(Mem p)(C n)h.
Proof. destruct n;try discriminate.
 - unfold memory;destruct(mem_head p)as[d|]eqn:E;try discriminate;rewrite(mem_exact _ E);destruct d;try discriminate;intro H;injection H as <-;lazymatch goal with |-valid ?x ?y ?g=>exact(@validated x y (Some g) g eq_refl eq_refl)end.
 - destruct p as[p|p];try discriminate;destruct p;try discriminate;destruct group;intro H;injection H as <-;lazymatch goal with |-valid ?x ?y ?g=>exact(@validated x y (Some g) g eq_refl eq_refl)end.
 - destruct p as[p|p];try discriminate;destruct p;try discriminate;destruct group;intro H;injection H as <-;lazymatch goal with |-valid ?x ?y ?g=>exact(@validated x y (Some g) g eq_refl eq_refl)end. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p|p][n|n|n]h E;try discriminate.
 - apply(@validated _ _ _ _ (raw_ok p n)E).
 - rewrite mem_table in E;destruct(RadixRAMTrie.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   destruct(@embedded _ _ Mem RadixRAMTrie.pos pos RadixRAMTrie.aux aux RadixRAMTrie.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMTrie.signature R)as[L[N[V[B[A Z]]]]];repeat split;assumption.
 - apply mem_ok,E.
 - apply(@validated _ _ _ _ (own_ok p n)E). Qed.
Print Assumptions signature.
