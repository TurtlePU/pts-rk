From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RAMPortGraph RAMPortTrace RAMPortFusion RAMPortAlgebra RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixDepthHost RadixRAMTrie RadixArgumentRead RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixDepthHost. Module J:=RadixJointNameHost. Module P:=RadixDepthPorts. Module V:=RadixSpanWalk. Module T:=RadixRAMTrie. Module W:=RadixBackendWire.
Inductive kind:Set:=Span|Dir.
Inductive dat:Set:=End(k:kind)|Bit(k:kind)(b:bool)|Nil|Cons|Range|Flag(b:bool)|DirRow|DirEnd|SrcNil.
Definition head s:H.label:=match s with End Span=>H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.K V.P.End)))))
 |Bit Span b=>H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.K(V.P.Bit b))))))
 |End Dir=>H.Base(J.src H.I.End)|Bit Dir b=>H.Base(J.src(H.I.Bit b))
 |Nil=>H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.C V.S.Nil)))))
 |Cons=>H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.C V.S.Cons)))))
 |Range=>H.Base(J.Calc(V.C V.Range))|Flag b=>H.installed(P.C(P.Flag b))
 |DirRow=>H.Base(J.Input(J.J.Scan RadixArgumentRead.Assoc))|DirEnd=>H.Base(J.Input(J.J.Scan RadixArgumentRead.EndMap))
 |SrcNil=>H.Base(J.src H.I.Nil)end.
Definition view k:=match k with
 |H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.K V.P.End)))))=>Some(End Span)
 |H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.K(V.P.Bit b))))))=>Some(Bit Span b)
 |H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.C V.S.Nil)))))=>Some Nil
 |H.Base(J.Calc(V.K(V.B.K(V.N.K(V.S.C V.S.Cons)))))=>Some Cons
 |H.Base(J.Calc(V.C V.Range))=>Some Range|H.Depth(P.C(P.Flag b))=>Some(Flag b)
 |H.Base(J.Input(J.J.Scan RadixArgumentRead.Assoc))=>Some DirRow|H.Base(J.Input(J.J.Scan RadixArgumentRead.EndMap))=>Some DirEnd
 |H.Base(J.Input q)=>match J.decode q with Some H.I.End=>Some(End Dir)|Some(H.I.Bit b)=>Some(Bit Dir b)|Some H.I.Nil=>Some SrcNil|_=>None end
 | _=> None end.
Lemma reflected z:view(head z)=Some z. Proof. destruct z;try destruct k;reflexivity. Qed.
Lemma faithful x z:view x=Some z->head z=x.
Proof. destruct x as[[q|q|q]|[q|q]|];try discriminate.
 - destruct q as[q|q|q|q|q];try solve[destruct q;try discriminate;intros E;now injection E as <-].
   unfold view;destruct(J.decode(J.J.Core q))as[t|]eqn:E;try discriminate;destruct t;try discriminate;intros G;injection G as <-;unfold head;now rewrite(J.faithful _ E).
 - destruct q as[[[[s|s]|s]|s]|s];destruct s;try discriminate;intros G;now injection G as <-.
 - destruct q;try discriminate;intros G;now injection G as <-.
Qed.
Definition tag b:=T.R.Small b false false false false false false.
Inductive cmd:Set:=Zip|LookSpan|LookFlag|Copy(pad:bool)|Back(k:kind)(b:bool)|Twin|NameCopy(z:bool)|StartCopy(z:bool)|EndCopy(z:bool)|
 Stored|Missing|Frame(z:bool)|NoSpan|NoFlag|Built|Carry|MapDir|KeyCopy|PosCopy|AgainPos|DStored|DNone|DFrame|DirBuilt|Saved|Resolve|AtSite|Receive|Finish|NoRoot|NoToken|Found(z:bool).
Inductive label:Set:=Old(h:H.label)|Mem(s:T.label)|C(s:cmd).
Definition pos k:=match k with Old s=>H.pos s|Mem s=>T.pos s|C Twin|C Built|C DirBuilt|C NoRoot|C NoToken|C(Found _)=>true|_=>false end.
Definition aux k:=match k with Old s=>H.aux s|Mem s=>T.aux s|C Zip|C(Frame _)|C Built=>4
 |C LookSpan|C Missing=>5|C LookFlag=>7|C(Copy _)|C(Back _ _)=>1|C Twin|C NoFlag|C MapDir|C DirBuilt=>2
 |C(NameCopy _)=>7|C(StartCopy _)=>8|C(EndCopy _)=>9|C Stored=>4|C NoSpan|C DFrame|C DNone=>3|C Carry=>9|C KeyCopy=>4|C PosCopy=>5|C DStored=>2|C Saved=>12|C AgainPos=>6|C Resolve|C NoRoot=>2|C Receive|C NoToken|C AtSite=>3|C Finish=>4|C(Found _)=>5 end.
Definition v:=@var label nat.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition old {A:Set} s(xs:list(term label A)):=node(Old(head s))xs.
Definition m {A:Set} s(xs:list(term label A)):=node(Mem(T.New s))xs.
Definition mb {A:Set} b(x:term label A):=node(Mem(T.hd(Digit b)))[x].
Definition nilw {A:Set}:term label A:=node(Mem(T.hd E))[].
Definition zip {A:Set}(ids spans flags dictionary o:term label A):=equation ids(c Zip[spans;flags;dictionary;o]).
Definition mapdir {A:Set}(dir dictionary o:term label A):=equation dir(c MapDir[dictionary;o]).
Definition drow p n:option(graph label nat):= match p,n with
 |End k,Copy pad=>Some(equation(c Twin[old(End k)[];if pad then mb false(mb false nilw)else nilw])(v 0))
 |Bit k b,Copy pad=>Some(equation(v 0)(c(Copy pad)[c(Back k b)[v 1]]))
 |Nil,Zip=>Some(equation(v 0)(c NoSpan[v 1;v 2;v 3]))
 |Nil,NoSpan=>Some(equation(v 0)(c NoFlag[v 1;v 2]))
 |SrcNil,NoFlag=>Some(equation(c Built[v 0;old Nil[];old Nil[];old SrcNil[]])(v 1))
 |Cons,Zip=>Some(equation(v 2)(c LookSpan[v 0;v 1;v 3;v 4;v 5]))
 |Range,LookSpan=>Some(equation(v 5)(c LookFlag[v 3;v 0;v 1;v 4;v 2;v 6;v 7]))
 |Flag z,LookFlag=>Some(equation(v 1)(c(Copy false)[c(NameCopy z)[v 2;v 3;v 4;v 5;v 0;v 6;v 7]]))
 |DirEnd,MapDir=>Some(equation(c DirBuilt[v 0;old DirEnd[]])(v 1))
 |DirRow,MapDir=>Some(equation(v 0)(c(Copy false)[c KeyCopy[v 1;v 2;v 3;v 4]]))
 |_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with
 |Twin,Back k b=>Some(equation(c Twin[old(Bit k b)[v 0];mb b(v 1)])(v 2))
 |Twin,NameCopy z=>Some(equation(v 2)(c(Copy false)[c(StartCopy z)[v 0;v 1;v 3;v 4;v 5;v 6;v 7;v 8]]))
 |Twin,StartCopy z=>Some(equation(v 4)(c(Copy false)[c(EndCopy z)[v 2;v 3;v 0;v 1;v 5;v 6;v 7;v 8;v 9]]))
 |Twin,EndCopy z=>Some(equation(v 9)(m T.Put[v 5;m(T.Value(tag z))[v 3;v 1];c Stored[v 6;v 7;v 8;c(Frame z)[v 2;v 4;v 0;v 10]]]))
 |Built,Frame z=>Some(equation(c Built[v 0;old Cons[v 4;v 1];old Range[v 5;v 6;v 2];old(Flag z)[v 3]])(v 7))
 |Twin,KeyCopy=>Some(equation(v 2)(c(Copy true)[c PosCopy[v 0;v 1;v 3;v 4;v 5]]))
 |Twin,PosCopy=>Some(equation(v 0)(c(Copy true)[c AgainPos[v 1;v 2;v 3;v 4;v 5;v 6]]))
 |Twin,AgainPos=>Some(equation(v 6)(m T.Put[v 4;m(T.Value(tag false))[v 1;v 2];c DStored[v 5;c DFrame[v 3;v 0;v 7]]]))
 |Built,Carry=>Some(mapdir(v 9)(m T.Nil[])(c Saved[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 10;v 11;v 12]))
 |DirBuilt,DFrame=>Some(equation(c DirBuilt[v 0;old DirRow[v 2;v 3;v 1]])(v 4))
 |_,_=>None end.
Definition memory p n:option(graph label nat):=match p,n with
 |T.New T.Reply,Resolve=>Some(equation(v 1)(c AtSite[v 0;v 2;v 3]))
 |T.New T.None_,AtSite=>Some(equation(c NoRoot[v 0;v 1])(v 2))
 |T.New(T.Value _),AtSite=>Some(equation(v 3)(m T.Read[v 0;c Receive[v 2;v 1;v 4]]))
 |T.New T.Reply,Receive=>Some(equation(v 1)(c Finish[v 2;v 0;v 3;v 4]))
 |T.New T.None_,Finish=>Some(equation(c NoToken[v 0;v 1;v 2])(v 3))
 |T.New(T.Value s),Finish=>Some(equation(c(Found(T.R.a0 s))[v 2;v 3;v 4;v 0;v 1])(v 5))
 |T.New T.Reply,Stored=>Some(equation(v 1)(c Missing[v 0;v 2;v 3;v 4;v 5]))
 |T.New T.None_,Missing=>Some(zip(v 1)(v 2)(v 3)(v 0)(v 4))
 |T.New T.Reply,DStored=>Some(equation(v 1)(c DNone[v 0;v 2;v 3]))
 |T.New T.None_,DNone=>Some(mapdir(v 1)(v 0)(v 2))
 |_,_=>None end.
Definition bridge:=zip(v 4)(v 7)(v 1)(m T.Nil[])(c Carry[v 0;v 2;v 3;v 5;v 6;v 8;v 9;v 10;v 11]).
Definition ext p n:option(graph label nat):=match p,n with H.Depth(P.C P.Done),H.Hold=>Some bridge|_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Old x,Old y=>match H.table x y with Some g=>Some(place Old g)|None=>ext x y end
 |Mem x,Mem y=>option_map(place Mem)(T.table x y)
 |Old x,C s=>match view x with Some z=>drow z s|None=>None end|Mem x,C s=>memory x s|C x,C y=>own x y|_,_=>None end.
Lemma front_hit p n g:H.table p n=Some g->table(Old p)(Old n)=Some(place Old g).
Proof. intro E;unfold table;now rewrite E. Qed.
Lemma mem_table p n:table(Mem p)(Mem n)=option_map(place Mem)(T.table p n). Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma validated p n z g:checked p n z=true->z=Some g->valid p n g.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L M] V0] B] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma data_ok p n:checked(Old(head p))(C n)(drow p n)=true.
Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:kind|-_=>destruct k end;reflexivity. Qed.
Lemma own_ok p n:checked(C p)(C n)(own p n)=true.
Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:kind|-_=>destruct k end;reflexivity. Qed.
Lemma mem_ok p n:checked(Mem p)(C n)(memory p n)=true.
Proof. destruct p as[p|p];[reflexivity|destruct p,n;reflexivity]. Qed.
Lemma ext_valid p n g:ext p n=Some g->valid(Old p)(Old n)g.
Proof. destruct p as[p|[p|p]|],n as[n|n|];try discriminate;destruct p;try discriminate;intros E;injection E as <-;apply(@validated _ _ (Some bridge) _);reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p|p][n|n|n]g E;try discriminate.
 - unfold table in E;destruct(H.table p n)as[z|]eqn:R;[injection E as <-;exact(@embedded _ _ Old H.pos pos H.aux aux H.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)H.signature R)|apply ext_valid,E].
 - unfold table in E;destruct(view p)as[z|]eqn:D;try discriminate;rewrite <-(faithful _ D);apply(@validated _ _ _ _ (data_ok z n)E).
 - rewrite mem_table in E;destruct(T.table p n)as[z|]eqn:R;try discriminate;injection E as <-;exact(@embedded _ _ Mem T.pos pos T.aux aux T.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)T.signature R).
 - exact(@validated _ _ _ _ (mem_ok p n)E).
 - exact(@validated _ _ _ _ (own_ok p n)E).
Qed.
Print Assumptions signature.
