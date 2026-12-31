From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOperandTokenHost RadixInternNumber RadixInternBank RadixScatterNextOpen RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixOperandTokenHost. Module N:=RadixInternNumber. Module S:=RadixInternScan. Module P:=RadixInternPorts.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Zero|Back0(b:bool)|Pair|First|Read|Translate|Back(b:bool)|Word|Splice|ConsBack|List_|Start|Saved(m:bool).
Inductive label:Set:=Input(s:H.label)|Names(s:N.label)|J(c:cmd).
Definition pos k:=match k with Input s=>H.pos s|Names s=>N.pos s|J Pair|J Word|J List_=>true|_=>false end.
Definition aux k:=match k with Input s=>H.aux s|Names s=>N.aux s|J Pair|J First|J Splice|J ConsBack=>2
 |J Start=>3|J(Saved _)=>4|_=>1 end.
Definition j {A:Set} c(xs:list(term label A)):=node(J c)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(Names(N.K(S.K s)))xs.
Definition sc {A:Set} s(xs:list(term label A)):=node(Names(N.K(S.C s)))xs.
Definition v:=@var label nat.
Inductive shape:Set:=End|Bit(b:bool)|Nil|Cons.
Definition name z:=match z with End=>H.fromX H.X.End|Bit b=>H.fromX(H.X.Bit b)|Nil=>H.Eval H.M.Nil|Cons=>H.Eval H.M.Cons end.
Definition decode p:=match H.viewM p with Some(H.M.Alu H.X.End)=>Some End|Some(H.M.Alu(H.X.Bit b))=>Some(Bit b)
 |Some(H.M.C H.M.Nil)=>Some Nil|Some(H.M.C H.M.Cons)=>Some Cons|_=>None end.
Lemma reflected z:decode(name z)=Some z. Proof. destruct z;reflexivity. Qed.
Lemma faithful p z:decode p=Some z->name z=p.
Proof. unfold decode;destruct(H.viewM p)as[[x|x]|]eqn:V;try discriminate;destruct x;try discriminate;intro E;injection E as <-;exact(H.minv _ V). Qed.
Definition bridge (m:bool):=equation(v 0)(j Zero[j First[v 1;j(Saved m)[v 2;v 3;v 4;v 5]]]).
Definition ext p n:option(graph label nat):=match n with H.New(H.Archive m)=>match decode p with Some Cons=>Some(bridge m)|_=>None end|_=>None end.
Definition readrow z n:option(graph label nat):=match z,n with
 |End,Zero=>Some(equation(j Pair[k P.End[];k P.End[]])(v 0))
 |Bit b,Zero=>Some(equation(v 0)(j Zero[j(Back0 b)[v 1]]))
 |Nil,Read=>Some(equation(j List_[sc S.Nil[]])(v 0))
 |Cons,Read=>Some(equation(v 0)(j Translate[j Splice[v 1;v 2]]))
 |End,Translate=>Some(equation(j Word[k P.End[]])(v 0))
 |Bit b,Translate=>Some(equation(v 0)(j Translate[j(Back b)[v 1]]))
 |_,_=>None end.
Definition owned p n:option(graph label nat):=match p,n with
 |Pair,Back0 b=>Some(equation(j Pair[k(P.Bit b)[v 0];k(P.Bit false)[v 1]])(v 2))
 |Pair,First=>Some(equation(v 2)(j Read[j Start[v 0;v 1;v 3]]))
 |Word,Back b=>Some(equation(j Word[k(P.Bit b)[v 0]])(v 1))
 |Word,Splice=>Some(equation(v 1)(j Read[j ConsBack[v 0;v 2]]))
 |List_,ConsBack=>Some(equation(j List_[sc S.Cons[v 1;v 0]])(v 2))
 |List_,Start=>Some(equation(sc S.Cons[v 1;v 0])(node(Names(N.C N.Walk))[v 2;sc S.Nil[];v 3]))
 |_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Input x,Input y=>match H.table x y with Some g=>Some(place Input g)|None=>ext x y end
 |Names x,Names y=>option_map(place Names)(N.table x y)
 |Input x,J c=>match decode x with Some z=>readrow z c|None=>None end
 |J x,J y=>owned x y|_,_=>None end.
Lemma input_hit p n g:H.table p n=Some g->table(Input p)(Input n)=Some(place Input g).
Proof. intro E;unfold table;now rewrite E. Qed.
Lemma names_table p n:table(Names p)(Names n)=option_map(place Names)(N.table p n).
Proof. reflexivity. Qed.
Definition valid p n g:=pos p=true /\ pos n=false /\ Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\
 bound_linear g /\ graph_arity aux g=true /\ size g<=12.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Lemma checked_valid p n z g:checked p n z=true->z=Some g->valid p n g.
Proof. intros H0 ->;unfold checked in H0;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H0.
 destruct H0 as[[[[[L R] F] B] G] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma read_good z n:checked(Input(name z))(J n)(readrow z n)=true.
Proof. destruct z,n;reflexivity. Qed.
Lemma own_good p n:checked(J p)(J n)(owned p n)=true.
Proof. destruct p,n;reflexivity. Qed.
Lemma ext_good p n g:ext p n=Some g->valid(Input p)(Input n)g.
Proof. unfold ext;destruct n as[x|x|x|x|x];try discriminate;destruct x;try discriminate;
 destruct(decode p)as[z|]eqn:D;try discriminate;destruct z;try discriminate.
 intros E;injection E as <-;rewrite <-(faithful _ D);apply (@checked_valid (Input(name Cons))(Input(H.New(H.Archive m)))(Some(bridge m)) _);reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros [p|p|p][n|n|n]g E;try discriminate.
 - unfold table in E;destruct(H.table p n)as[z|]eqn:B.
   + injection E as <-;exact(@embedded _ _ Input H.pos pos H.aux aux H.table 12 p n z (fun _=>eq_refl)(fun _=>eq_refl)H.signature B).
   + apply ext_good,E.
 - unfold table in E;destruct(decode p)as[z|]eqn:D;try discriminate;rewrite <-(faithful _ D);exact(@checked_valid _ _ _ _ (read_good z n) E).
 - rewrite names_table in E;destruct(N.table p n)as[z|]eqn:B;try discriminate;injection E as <-.
   destruct(@embedded _ _ Names N.pos pos N.aux aux N.table 6 p n z (fun _=>eq_refl)(fun _=>eq_refl)N.signature B)as[L[R[G[T[A M]]]]];repeat split;auto;lia.
 - exact(@checked_valid _ _ _ _ (own_good p n) E).
Qed.
Lemma transfer {X A B:Set}(i:X->label)(f:A->term label B)(a:X->bool)(t:X->X->option(graph@{Set Set Set Set} X nat)):
 (forall s,pos(i s)=a s)->(forall p n g,t p n=Some g->table(i p)(i n)=Some(place i g))->
 forall g u d b,W.path a t g d b u->W.path pos table(graft i f g)d b(graft i f u).
Proof. intros Z Rows g u d b Run;induction Run as[g|g mid v n w h Hit Run IH].
 - apply W.idle.
 - eapply W.step;[|exact IH];destruct Hit as[l r rhs X0];apply W.firing.
   exact(@RadixScatterNextOpen.graft_hit _ _ i a pos t table Z Rows A B f _ _ _ X0).
Qed.
Print Assumptions signature.
