From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixArgumentHost RadixOperandClassHost RadixSpanWalk.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module J:=RadixArgumentHost.
Module I:=RadixOperandClassHost.
Module V:=RadixSpanWalk.
Inductive cmd:Set:=Zero|Back0(b:bool)|Pair|First|Read|Translate|Back(b:bool)|Word|Splice|ConsBack|Lists|Start|Saved.
Inductive label:Set:=Input(s:J.label)|Calc(s:V.label)|C(s:cmd).
Definition pos k:=match k with Input s=>J.pos s|Calc s=>V.pos s|C Pair|C Word|C Lists=>true|_=>false end.
Definition aux k:=match k with Input s=>J.aux s|Calc s=>V.aux s|C First|C Start|C Saved=>5
 |C Pair|C Word|C Lists|C Splice=>2|C ConsBack=>3|_=>1 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(Calc(V.K(V.B.K(V.N.K(V.S.K s)))))xs.
Definition sc {A:Set} s(xs:list(term label A)):=node(Calc(V.K(V.B.K(V.N.K(V.S.C s)))))xs.
Definition vc {A:Set} s(xs:list(term label A)):=node(Calc(V.C s))xs.
Definition src z:=Input(J.Core(I.name z)).
Definition b {A:Set} z(xs:list(term label A)):=node(src z)xs.
Definition v:=@var label nat.
Definition decode p:=match p with J.Core y=>I.decode y|_=>None end.
Lemma faithful p z:decode p=Some z->src z=Input p.
Proof. destruct p;try discriminate;intro E;unfold src;now rewrite(I.faithful _ E). Qed.
Definition bridge:=equation(v 0)(c Zero[c First[v 1;v 2;v 3;v 4;v 5]]).
Definition ext p n:option(graph label nat):=match n with J.New J.Finish=>match decode p with Some I.Cons=>Some bridge|_=>None end|_=>None end.
Definition readrow z s:option(graph label nat):=match z,s with
 |I.End,Zero=>Some(equation(c Pair[b I.End[];k V.P.End[]])(v 0))
 |I.Bit a,Zero=>Some(equation(v 0)(c Zero[c(Back0 a)[v 1]]))
 |I.Nil,Read=>Some(equation(c Lists[sc V.S.Nil[];b I.Nil[]])(v 0))
 |I.Cons,Read=>Some(equation(v 0)(c Translate[c Splice[v 1;v 2]]))
 |I.End,Translate=>Some(equation(c Word[k V.P.End[];b I.End[]])(v 0))
 |I.Bit a,Translate=>Some(equation(v 0)(c Translate[c(Back a)[v 1]]))
 |_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with
 |Pair,Back0 a=>Some(equation(c Pair[b(I.Bit a)[v 0];k(V.P.Bit false)[v 1]])(v 2))
 |Pair,First=>Some(equation(b I.Cons[v 0;v 2])(c Read[c Start[v 1;v 3;v 4;v 5;v 6]]))
 |Word,Back a=>Some(equation(c Word[k(V.P.Bit a)[v 0];b(I.Bit a)[v 1]])(v 2))
 |Word,Splice=>Some(equation(v 2)(c Read[c ConsBack[v 0;v 1;v 3]]))
 |Lists,ConsBack=>Some(equation(c Lists[sc V.S.Cons[v 2;v 0];b I.Cons[v 3;v 1]])(v 4))
 |Lists,Start=>Some(equation(v 0)(node(Calc(V.K(V.B.C V.B.Walk)))[v 2;sc V.S.Nil[];vc V.Launch[vc V.Index[c Saved[v 1;v 3;v 4;v 5;v 6]]]]))
 |_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Input x,Input y=>match J.table x y with Some g=>Some(place Input g)|None=>ext x y end
 |Calc x,Calc y=>option_map(place Calc)(V.table x y)
 |Input x,C c=>match decode x with Some z=>readrow z c|None=>None end
 |C x,C y=>own x y|_,_=>None end.
Lemma input_hit p n g:J.table p n=Some g->table(Input p)(Input n)=Some(place Input g).
Proof. intro E;unfold table;now rewrite E. Qed.
Lemma run_table p n:table(Calc p)(Calc n)=option_map(place Calc)(V.table p n). Proof. reflexivity. Qed.
Definition valid p n g:=pos p=true /\ pos n=false /\ Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\
 bound_linear g /\ graph_arity aux g=true /\ size g<=12.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Lemma checked_valid p n z g:checked p n z=true->z=Some g->valid p n g.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as[[[[[L N] V0] B] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma ext_valid p n g:ext p n=Some g->valid(Input p)(Input n)g.
Proof. unfold ext;destruct n as[x|x|x|x|x];try discriminate;destruct x;try discriminate.
 destruct(decode p)as[z|]eqn:E;try discriminate;destruct z;try discriminate;intros H;injection H as <-;rewrite <-(faithful _ E);
 apply(@checked_valid (src I.Cons)(Input(J.New J.Finish))(Some bridge) _);reflexivity. Qed.
Lemma reader z n:checked(src z)(C n)(readrow z n)=true. Proof. destruct z,n;reflexivity. Qed.
Lemma owner p n:checked(C p)(C n)(own p n)=true. Proof. destruct p,n;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p|p][n|n|n]g E;try discriminate.
 - unfold table in E;destruct(J.table p n)as[z|]eqn:B.
   + injection E as <-;exact(@embedded _ _ Input J.pos pos J.aux aux J.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)J.signature B).
   + apply ext_valid,E.
 - unfold table in E;destruct(decode p)as[z|]eqn:B;try discriminate;rewrite <-(faithful _ B);exact(@checked_valid _ _ _ _ (reader z n)E).
 - rewrite run_table in E;destruct(V.table p n)as[z|]eqn:B;try discriminate;injection E as <-.
   destruct(@embedded _ _ Calc V.pos pos V.aux aux V.table 6 p n z(fun _=>eq_refl)(fun _=>eq_refl)V.signature B)as[L[R[G[T[A M]]]]];repeat split;auto;lia.
 - exact(@checked_valid _ _ _ _ (owner p n)E).
Qed.
Print Assumptions signature.
