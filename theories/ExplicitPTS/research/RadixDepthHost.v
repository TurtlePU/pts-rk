From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortFusion RAMPortAlgebra RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixJointNameHost RadixDepthPorts RadixBackendWire RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module J:=RadixJointNameHost. Module P:=RadixDepthPorts. Module D:=RadixDepthMax.
Module I:=RadixOperandClassHost. Module V:=RadixSpanWalk. Module W:=RadixBackendWire.
Inductive label:Set:=Base(s:J.label)|Depth(s:P.label)|Hold.
Definition pos k:=match k with Base s=>J.pos s|Depth s=>P.pos s|Hold=>false end.
Definition aux k:=match k with Base s=>J.aux s|Depth s=>P.aux s|Hold=>10 end.
Definition shared s:=match s with P.K D.End=>Some I.End|P.K(D.Bit b)=>Some(I.Bit b)|P.C P.Cons=>Some I.Cons|P.C P.Nil=>Some I.Nil|_=>None end.
Definition data z:=match z with I.End=>P.K D.End|I.Bit b=>P.K(D.Bit b)|I.Cons=>P.C P.Cons|I.Nil=>P.C P.Nil end.
Definition installed s:=match shared s with Some z=>Base(J.src z)|None=>Depth s end.
Definition decode s:=match s with Base(J.Input p)=>option_map data(J.decode p)|Depth p=>match shared p with Some _=>None|None=>Some p end|_=>None end.
Lemma shared_data z:shared(data z)=Some z. Proof. destruct z;reflexivity. Qed.
Lemma shared_inv p z:shared p=Some z->data z=p. Proof. destruct p as[p|p];destruct p;try discriminate;intros E;now injection E as <-. Qed.
Lemma reflect p:decode(installed p)=Some p.
Proof. unfold installed;destruct(shared p)as[z|]eqn:H.
 - rewrite <-(shared_inv _ H);destruct z;reflexivity.
 - cbn [decode];now rewrite H.
Qed.
Lemma faithful p x:decode p=Some x->installed x=p.
Proof. destruct p as[[p|p|p]|p|];try discriminate.
 - unfold decode;destruct(J.decode p)as[z|]eqn:H;try discriminate;intros E;injection E as <-;unfold installed;rewrite shared_data,(J.faithful _ H);reflexivity.
 - unfold decode;destruct(shared p)eqn:H;try discriminate;intros E;injection E as <-;unfold installed;now rewrite H.
Qed.
Lemma polarity s:pos(installed s)=P.pos s. Proof. destruct s as[s|s];destruct s;reflexivity. Qed.
Lemma arity s:aux(installed s)=P.aux s. Proof. destruct s as[s|s];destruct s;reflexivity. Qed.
Definition v:=@var label nat.
Definition bridge:=equation(v 6)(node(installed(P.C P.Reverse))[node(installed(P.C P.Nil))[];node Hold[v 0;v 1;v 2;v 3;v 4;v 5;v 7;v 8;v 9;v 10]]).
Definition ext p n:option(graph label nat):= match p,n with J.Calc(V.C V.Located),J.C J.Saved=>Some bridge|_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Base x,Base y=>match J.table x y with Some g=>Some(place Base g)|None=>ext x y end
 |_,Depth y=>match shared y,decode p with None,Some x=>option_map(place installed)(P.table x y)|_,_=>None end
 |_,_=>None end.
Lemma input_hit p n g:J.table p n=Some g->table(Base p)(Base n)=Some(place Base g).
Proof. intro H;unfold table;now rewrite H. Qed.
Lemma read_hit p n g:P.table p n=Some g->table(installed p)(installed n)=Some(place installed g).
Proof. intro H;assert(N:shared n=None).
 { destruct(shared n)as[z|]eqn:E;auto;pose proof(@P.signature p n g H)as[_ [Neg _]];rewrite <-(shared_inv _ E)in Neg;destruct z;discriminate. }
 assert(B:forall y,table y(Depth n)=match shared n,decode y with None,Some x=>option_map(place installed)(P.table x n)|_,_=>None end)by(intro y;destruct y;reflexivity).
 unfold installed at 2;rewrite N,B,N,reflect,H;reflexivity. Qed.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma bridge_ok p n g:ext p n=Some g->valid(Base p)(Base n)g.
Proof. destruct p as[p|[p|p]|p],n as[n|n|n];try discriminate;destruct p,n;try discriminate;intros E;injection E as <-;
 split;[reflexivity|];split;[reflexivity|];split;[apply conservation;reflexivity|];split;[apply internal_ok;reflexivity|];split;[reflexivity|cbn;lia].
Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g H;destruct n as[n|n|];[destruct p as[p|p|];try discriminate| |destruct p;discriminate].
 - unfold table in H;destruct(J.table p n)as[z|]eqn:F;[injection H as <-;exact(@embedded _ _ Base J.pos pos J.aux aux J.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)J.signature F)|apply bridge_ok,H].
 - assert(E:table p(Depth n)=match shared n,decode p with None,Some x=>option_map(place installed)(P.table x n)|_,_=>None end)by(destruct p;reflexivity).
   rewrite E in H;destruct(shared n)eqn:N;try discriminate;destruct(decode p)as[x|]eqn:F;try discriminate;destruct(P.table x n)as[z|]eqn:G;try discriminate;injection H as <-.
   rewrite <-(faithful _ F);assert(Y:installed n=Depth n)by(unfold installed;rewrite N;reflexivity);rewrite <-Y.
   destruct(@embedded _ _ installed P.pos pos P.aux aux P.table 8 x n z polarity arity P.signature G)as[L[R[T[B[A M]]]]];repeat split;try assumption;lia.
Qed.
Lemma transfer {S A B:Set}(j:S->label)(f:A->term label B)(a:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat)):
 (forall s,pos(j s)=a s)->(forall p n g,t p n=Some g->table(j p)(j n)=Some(place j g))->
 forall g d v h,W.path a t g d v h->W.path pos table(graft j f g)d v(graft j f h).
Proof. intros Pol Hit g d v h Run;induction Run;[constructor|];eapply W.step;[|exact IHRun];destruct H;apply W.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ j a pos t table Pol Hit A B f _ _ _ H). Qed.
Print Assumptions signature.
