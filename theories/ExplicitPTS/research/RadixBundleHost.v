From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixGroupCollect RadixViewPieces.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module G:=RadixGroupCollect.
Module P:=RadixViewPieces.
Module R:=RadixPorts.
Inductive cmd:Set:=Start|Base|Many|NoKey|Key|Read|At|Word1|BitBack(b:bool)|Word|First|Second|Rest|List_|Need
 |Clone|Twins|CloneBit(b:bool)|CloneLeft|CloneRight|AtTwins|UseHeader|Fields1|Fields2|Fields3|After|Prepend|Directory|Resolved.
Inductive label:Set:=Groups(s:G.label)|Pieces(s:P.label)|C(s:cmd).
Definition pos k:=match k with Groups s=>G.pos s|Pieces s=>P.pos s|C Base|C NoKey|C Key|C Word|C List_|C Twins|C Directory|C Resolved=>true|_=>false end.
Definition aux k:=match k with Groups s=>G.aux s|Pieces s=>P.aux s|C AtTwins|C First|C Second|C Rest|C Directory=>3
 |C Start|C Many|C After|C Prepend=>4|C NoKey=>0|C Need|C UseHeader=>6|C Fields1=>7|C Fields2=>8|C Fields3=>9
 |C At|C Twins|C CloneLeft|C CloneRight=>2|C Resolved=>5|_=>1 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition g {A:Set} s(xs:list(term label A)):=node(Groups(G.C s))xs.
Definition p {A:Set} s(xs:list(term label A)):=node(Pieces(P.C s))xs.
Definition data {A:Set} s(xs:list(term label A)):=node(Pieces(P.K(P.M.K s)))xs.
Definition v:=@var label nat.
Definition nil {A:Set}:term label A:=data R.EndKey[].
Definition cons_ {A:Set}(a b:term label A):=data R.Branch[a;b].
Definition pair {A:Set}(a b:term label A):=data R.Single[a;b].
Definition calc {A:Set} words h key rest pin cap(o:term label A):=equation h(c Clone[c UseHeader[words;key;rest;pin;cap;o]]).
Definition run {A:Set} gs h pin cap(o:term label A):=equation gs(c Many[h;pin;cap;o]).
Definition returned {A:Set} vs ks h pin cap(o:term label A):=equation(c Resolved[vs;ks;h;pin;cap])o.
Definition table(x y:label):option(graph label nat):=match y,x with
 |Groups n,Groups s=>option_map(place Groups)(G.table s n)
 |Pieces n,Pieces s=>option_map(place Pieces)(P.table s n)
 |C Start,Groups(G.C G.Collected)=>Some(run(c Base[v 0])(v 1)(v 2)(v 3)(v 4))
 |C Many,C Base=>Some(calc nil(v 1)(c NoKey[])(v 0)(v 2)(v 3)(v 4))
 |C Many,Groups(G.C G.Entry)=>Some(equation(v 1)(c Read[c Need[v 0;v 2;v 3;v 4;v 5;v 6]]))
 |C Many,Groups(G.C G.Stop)=>Some(returned nil(g G.Stop[])(v 0)(v 1)(v 2)(v 3))
 |C Read,Groups(G.C G.Stop)=>Some(equation(c List_[nil])(v 0))
 |C Read,Groups(G.C G.Key)=>Some(equation(v 0)(c At[v 1;v 2]))
 |C At,Groups(G.C G.Bounds)=>Some(equation(v 0)(c Word1[c First[v 1;v 2;v 3]]))
 |C Word1,Groups(G.K G.T.End)=>Some(equation(c Word[nil])(v 0))
 |C Word1,Groups(G.K(G.T.Bit b))=>Some(equation(v 0)(c Word1[c(BitBack b)[v 1]]))
 |C(BitBack b),C Word=>Some(equation(c Word[data(R.Digit b)[v 0]])(v 1))
 |C First,C Word=>Some(equation(v 1)(c Word1[c Second[v 0;v 2;v 3]]))
 |C Second,C Word=>Some(equation(v 2)(c Read[c Rest[v 1;v 0;v 3]]))
 |C Rest,C List_=>Some(equation(c List_[cons_(pair(v 1)(v 2))(v 0)])(v 3))
 |C Need,C List_=>Some(calc(v 0)(v 3)(c Key[v 1])(v 2)(v 4)(v 5)(v 6))
 |C Clone,Pieces(P.K(P.M.K R.EndKey))=>Some(equation(c Twins[nil;nil])(v 0))
 |C Clone,Pieces(P.K(P.M.K(R.Digit b)))=>Some(equation(v 0)(c Clone[c(CloneBit b)[v 1]]))
 |C(CloneBit b),C Twins=>Some(equation(c Twins[data(R.Digit b)[v 0];data(R.Digit b)[v 1]])(v 2))
 |C Clone,Pieces(P.K(P.M.K R.Branch))=>Some(equation(v 0)(c Clone[c CloneLeft[v 1;v 2]]))
 |C CloneLeft,C Twins=>Some(equation(v 2)(c Clone[c CloneRight[cons_(v 0)(v 1);v 3]]))
 |C CloneRight,C Twins=>Some(equation(v 2)(c AtTwins[v 0;v 1;v 3]))
 |C AtTwins,Pieces(P.K(P.M.K R.Branch))=>Some(equation(c Twins[cons_(v 0)(v 2);cons_(v 1)(v 3)])(v 4))
 |C UseHeader,C Twins=>Some(equation(v 0)(c Fields1[v 1;v 2;v 3;v 4;v 5;v 6;v 7]))
 |C Fields1,Pieces(P.K(P.M.K R.Branch))=>Some(equation(v 1)(c Fields2[v 0;v 2;v 3;v 4;v 5;v 6;v 7;v 8]))
 |C Fields2,Pieces(P.K(P.M.K R.Branch))=>Some(equation(v 1)(c Fields3[v 0;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 9]))
 |C Fields3,Pieces(P.K(P.M.K R.Branch))=>Some(equation(v 5)(p P.Walk[v 3;v 1;v 2;v 8;v 0;v 9;nil;c After[v 4;v 6;v 7;v 10]]))
 |C After,Pieces(P.C P.Output)=>Some(run(v 6)(v 4)(v 1)(v 2)(c Prepend[v 0;v 5;v 3;v 7]))
 |C Prepend,C Resolved=>Some(returned(cons_(v 5)(v 0))(c Directory[v 6;v 7;v 1])(v 2)(v 3)(v 4)(v 8))
 |_,_=>None end.
Lemma groups_table a b:table(Groups a)(Groups b)=option_map(place Groups)(G.table a b). Proof. reflexivity. Qed.
Lemma pieces_table a b:table(Pieces a)(Pieces b)=option_map(place Pieces)(P.table a b). Proof. reflexivity. Qed.
Definition checked p n:=match p,n with Groups _,Groups _|Pieces _,Pieces _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[[p|p]|[[p|p]|p]|p],n as[n|n|n];try reflexivity;destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 8.
Proof. intros[p|p|p][n|n|n]g E;try discriminate.
 - rewrite groups_table in E;destruct(G.table p n)as[z|]eqn:T;try discriminate;injection E as <-;
   destruct(@embedded _ _ Groups G.pos pos G.aux aux G.table 7 p n z(fun _=>eq_refl)(fun _=>eq_refl)G.signature T)as[L[R1[V[D[A Z]]]]];repeat split;auto;lia.
 - pose proof(local(Groups p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
 - rewrite pieces_table in E;destruct(P.table p n)as[z|]eqn:T;try discriminate;injection E as <-;
   destruct(@embedded _ _ Pieces P.pos pos P.aux aux P.table 7 p n z(fun _=>eq_refl)(fun _=>eq_refl)P.signature T)as[L[R1[V[D[A Z]]]]];repeat split;auto;lia.
 - pose proof(local(Pieces p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
 - pose proof(local(C p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Print Assumptions signature.
