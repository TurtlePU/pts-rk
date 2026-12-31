From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortTrace RAMPortFusion RAMPortAlgebra RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPoolCollect RadixPositionPorts RadixJointInput RadixArgumentFlow RadixOperandForest RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Module P:=RadixPoolCollect. Module O:=RadixOperandOwner. 
Module OldCopy:=RadixOperandCopy. Module Sh:=RadixOperandShare. Module W:=RadixBackendWire.
Inductive ctrl:Set:=Launch|Cloned(mode:bool)|Numerals(mode:bool)|Tree(mode:bool)|Start(mode:bool)|Clear|Enumerate|Seal|Ready(mode:bool)|Saved|ReadBody|Body|ReadDomain|Domain|Answer|Evidence(z:bool).
Inductive label:Set:=K(s:RadixPositionPorts.label)|Pick(c:P.cmd)|C(c:ctrl).
Definition fromA s:=K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input s))).
Definition fromO s:=fromA(RadixArgumentHost.fromO s).
Definition installed s:=match s with P.K k=>fromO k|P.C c=>Pick c end.
Definition mapO x:=match x with K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input s)))=>RadixArgumentHost.viewO s|_=>None end.
Definition view x:=match x with Pick c=>Some(P.C c)|_=>option_map P.K(mapO x)end.
Definition pos k:=match k with K s=>RadixPositionPorts.pos s|Pick c=>P.pos(P.C c)|C(Evidence _)=>true|C _=>false end.
Definition aux k:=match k with K s=>RadixPositionPorts.aux s|Pick c=>P.aux(P.C c)|C Launch|C Clear=>2|C(Cloned _)|C Seal=>4
 |C(Numerals _)|C(Tree _)|C(Ready _)=>5|C(Start _)=>6|C Enumerate|C Saved=>3|C ReadBody=>5|C Body|C ReadDomain|C Answer=>6|C Domain=>7|C(Evidence _)=>10 end.
Definition v:=@var label nat.
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition pick {U:Set} s(xs:list(term label U)):=node(Pick s)xs.
Definition orig {U:Set} s(xs:list(term label U)):=node(K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input s))))xs.
Definition oz {U:Set} s(xs:list(term label U)):=node(fromO(O.C s))xs.
Definition aa {U:Set} s(xs:list(term label U)):=node(K(RadixPositionPorts.Old(RadixPositionPorts.head s)))xs.
Definition zc {U:Set} s(xs:list(term label U)):=node(K(RadixPositionPorts.C s))xs.
Definition ready m:=RadixArgumentHost.Core(RadixOperandTokenFlow.data(RadixJointInput.B.New(RadixJointInput.B.Ready m))).
Definition clone s:=RadixArgumentHost.Core(RadixArgumentHost.H.Core(Sh.Copy s)).
Definition start:=RadixArgumentHost.Core(RadixArgumentHost.H.Core(Sh.Local Sh.Start)).
Definition cfg:=RadixArgumentHost.Core(RadixArgumentHost.H.New RadixArgumentHost.H.Config).
Inductive event:Set:=Relocated(m:bool)|ClonePair|Digits|Numbered|Cell(b:bool)|Empty|Indexed|Reply|Value(s:RadixPositionPorts.T.R.small)|Closed(b:bool).
Definition name e:=match e with Relocated m=>fromA(ready m)|ClonePair=>fromA(clone OldCopy.Pair)|Digits=>fromO(O.C O.Digits)|Numbered=>fromO(O.C O.Done)
 |Cell b=>Pick(P.Slot b)|Empty=>Pick P.Nil|Indexed=>K(RadixPositionPorts.C RadixPositionPorts.DirBuilt)|Reply=>K(RadixPositionPorts.Mem(RadixPositionPorts.T.New RadixPositionPorts.T.Reply))|Value s=>K(RadixPositionPorts.Mem(RadixPositionPorts.T.New(RadixPositionPorts.T.Value s)))|Closed b=>K(RadixPositionPorts.C(RadixPositionPorts.Found b))end.
Definition incoming k:=match k with
 |K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input(RadixArgumentHost.Core(RadixArgumentHost.H.Core(Sh.Old(RadixArgumentHost.I.Old(RadixJointInput.B.New(RadixJointInput.B.Ready m)))))))))=>Some(Relocated m)
 |K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input(RadixArgumentHost.Core(RadixArgumentHost.H.Core(Sh.Copy OldCopy.Pair))))))=>Some ClonePair
 |K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input(RadixArgumentHost.Num O.Digits))))=>Some Digits|K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input(RadixArgumentHost.Num O.Done))))=>Some Numbered
 |Pick(P.Slot b)=>Some(Cell b)|Pick P.Nil=>Some Empty|K(RadixPositionPorts.C RadixPositionPorts.DirBuilt)=>Some Indexed
 |K(RadixPositionPorts.Mem(RadixPositionPorts.T.New RadixPositionPorts.T.Reply))=>Some Reply|K(RadixPositionPorts.Mem(RadixPositionPorts.T.New(RadixPositionPorts.T.Value s)))=>Some(Value s)|K(RadixPositionPorts.C(RadixPositionPorts.Found b))=>Some(Closed b)
 |_=>None end.
Definition checkbyte k:=match k with K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input a)))=>RadixArgumentHost.word_head a|_=>None end.
Definition rules e n:option(graph label nat):= match e,n with
 |Reply,ReadBody=>Some(equation(v 1)(c Body[v 0;v 2;v 3;v 4;v 5;v 6]))
 |Value _,Body=>Some(equation(v 2)(node(K(RadixPositionPorts.Mem(RadixPositionPorts.T.New RadixPositionPorts.T.Read)))[v 3;c ReadDomain[v 0;v 1;v 4;v 5;v 6;v 7]]))
 |Reply,ReadDomain=>Some(equation(v 1)(c Domain[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 |Value _,Domain=>Some(equation(v 6)(node(K(RadixPositionPorts.Mem(RadixPositionPorts.T.New RadixPositionPorts.T.Read)))[v 5;zc RadixPositionPorts.Resolve[v 7;c Answer[v 2;v 3;v 4;v 0;v 1;v 8]]]))
 |Closed b,Answer=>Some(equation(c(Evidence b)[v 5;v 0;v 1;v 6;v 7;v 8;v 9;v 2;v 3;v 4])(v 10))
 |Relocated m,Launch=>Some(equation(v 0)(orig(clone OldCopy.Clone)[c(Cloned m)[v 3;v 1;v 2;v 4]]))
 |ClonePair,Cloned m=>Some(equation(v 2)(oz(O.Tick false)[c(Numerals m)[v 0;v 1;v 3;v 4;v 5]]))
 |Digits,Numerals m=>Some(equation(v 2)(oz O.Assign[v 0;c(Tree m)[v 1;v 3;v 4;v 5;v 6]]))
 |Numbered,Tree m=>Some(equation(v 2)(oz(O.Tick false)[c(Start m)[v 0;v 1;v 3;v 4;v 5;v 6]]))
 |Digits,Start m=>Some(equation(v 3)(c Clear[pick(P.Push RadixOperandForest.File)[v 2;pick P.Stop[]];pick P.Resume[pick P.Nil[];
 c Enumerate[v 0;aa RadixPositionPorts.DirEnd[];c(Ready m)[v 4;v 1;v 5;v 6;v 7]]]]))
 |Cell _,Enumerate=>Some(equation(v 2)(oz(O.Tick true)[c Seal[v 0;v 1;v 3;v 4]]))
 |Digits,Seal=>Some(equation(v 3)(c Enumerate[v 1;aa RadixPositionPorts.DirRow[v 2;v 0;v 4];v 5]))
 |Empty,Enumerate=>Some(equation(v 0)(c Clear[v 1;zc RadixPositionPorts.MapDir[node(K(RadixPositionPorts.Mem(RadixPositionPorts.T.New RadixPositionPorts.T.Nil)))[];v 2]]))
 |Indexed,Ready m=>Some(equation(orig(ready m)[v 2;v 4;v 5])(orig start[orig cfg[v 3;c Saved[v 0;v 1;v 6]]]))
 |_,_=>None end.
Definition clears k:option(graph label nat):=match checkbyte k with Some(Some _)=>Some(equation(v 0)(c Clear[v 1;v 2]))|Some None=>Some(equation(v 0)(v 1))|_=>None end.
Definition table(p n:label):option(graph label nat):=match n with
 |K y=>match p with K x=>option_map(place K)(RadixPositionPorts.table x y)|_=>None end
 |Pick s=>match view p with Some x=>option_map(place installed)(P.table x(P.C s))|_=>None end
 |C Clear=>clears p|C s=>match incoming p with Some e=>rules e s|_=>None end end.
Lemma front p n:table(K p)(K n)=option_map(place K)(RadixPositionPorts.table p n). Proof. reflexivity. Qed.
Lemma reflected k:view(installed k)=Some k.
Proof. destruct k;[unfold view,installed,fromO,fromA,mapO;now rewrite RadixArgumentHost.oref|reflexivity]. Qed.
Lemma faithful x k:view x=Some k->installed k=x.
Proof. intros E;unfold view,mapO in E;destruct x as[x|c|c];[destruct x as[x|x|x];try discriminate;destruct x as[x|x|];try discriminate;destruct x as[x|x|x];try discriminate|
 injection E as <-;reflexivity|discriminate].
 destruct(RadixArgumentHost.viewO x)as[s|]eqn:H0;try discriminate;injection E as <-;unfold installed,fromO,fromA;now rewrite(RadixArgumentHost.oinv _ H0). Qed.
Lemma polarity s:pos(installed s)=P.pos s. Proof. destruct s;[apply RadixArgumentHost.opol|reflexivity]. Qed.
Lemma arity s:aux(installed s)=P.aux s. Proof. destruct s;[apply RadixArgumentHost.oaux|reflexivity]. Qed.
Lemma ohit p n g:O.table p n=Some g->table(fromO p)(fromO n)=Some(place fromO g).
Proof. intro E;pose proof(@RadixArgumentHost.ohit _ _ _ E)as H0;pose proof(@RadixJointNameHost.input_hit _ _ _ H0)as H1;
 pose proof(@RadixDepthHost.input_hit _ _ _ H1)as H2;pose proof(@RadixPositionPorts.front_hit _ _ _ H2)as H3;
 unfold fromO,fromA;rewrite front,H3;cbn [option_map];now rewrite !place_twice. Qed.
Lemma pick_hit p n g:P.table p n=Some g->table(installed p)(installed n)=Some(place installed g).
Proof. destruct n as[n|n].
 - destruct p as[p|p];[rewrite P.inherited;destruct(O.table p n)as[z|]eqn:R;try discriminate;intro E;injection E as <-;
  rewrite place_twice;apply ohit,R|destruct n;discriminate].
 - intro R;change(match view(installed p)with Some x=>option_map(place installed)(P.table x(P.C n))|None=>None end=Some(place installed g));now rewrite reflected,R.
Qed.
Lemma incoming_inv p e:incoming p=Some e->name e=p.
Proof. intro E;unfold incoming in E;repeat match type of E with context[match ?x with _=>_ end]=>is_var x;destruct x;cbn iota in E end;try discriminate;
 injection E as <-;reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma validated p n z g:checked p n z=true->z=Some g->valid p n g.
Proof. intros H0 ->;unfold checked in H0;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H0;
 destruct H0 as[[[[[L N] F0] B] Y] Z0];repeat split;auto using conservation,internal_ok. Qed.
Lemma rules_ok e n:checked(name e)(C n)(rules e n)=true. Proof. destruct e,n;reflexivity. Qed.
Lemma clear_ok p g:clears p=Some g->valid p(C Clear)g.
Proof. unfold clears,checkbyte;destruct p as[[[[a|a|a]|a|]|a|a]|a|a];try discriminate.
 destruct(RadixArgumentHost.word_head a)as[[b|]|]eqn:E;try discriminate;intros G0;injection G0 as <-;
 [apply RadixArgumentHost.head_bit in E|apply RadixArgumentHost.head_end in E];subst a;match goal with |-valid ?p ?n ?g=>apply(@validated p n (Some g) g)end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g E;destruct n as[n|n|n].
 - destruct p as[p|p|p];try discriminate;rewrite front in E;destruct(RadixPositionPorts.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   exact(@embedded _ _ K RadixPositionPorts.pos pos RadixPositionPorts.aux aux RadixPositionPorts.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixPositionPorts.signature R).
 - change(match view p with Some x=>option_map(place installed)(P.table x(P.C n))|_=>None end=Some g)in E;destruct(view p)as[x|]eqn:Find;try discriminate;
   destruct(P.table x(P.C n))as[z|]eqn:R;try discriminate;injection E as <-;rewrite <-(faithful _ Find).
   destruct(@embedded _ _ installed P.pos pos P.aux aux P.table 8 x(P.C n)z polarity arity P.signature R)as[L[R'[F0[B[A0 M]]]]];repeat split;try assumption;lia.
 - destruct n;try exact(clear_ok _ E);
   match type of E with table p(C ?k)=Some g=>change(match incoming p with Some e=>rules e k|_=>None end=Some g)in E end;
   destruct(incoming p)as[e|]eqn:V0;try discriminate;rewrite <-(incoming_inv _ V0);exact(@validated _ _ _ _ (rules_ok e _)E).
Qed.
Lemma transfer {S X Y:Set}(j:S->label)(f:X->term label Y)(a:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat)):
 (forall s,pos(j s)=a s)->(forall p n g,t p n=Some g->table(j p)(j n)=Some(place j g))->
 forall g d v h,W.path a t g d v h->W.path pos table(graft j f g)d v(graft j f h).
Proof. intros Pol Hit g d v h Run;induction Run as[g|g u v n w h Fire Path IH];[apply W.idle|];eapply W.step;[|exact IH];destruct Fire as[x y rhs E];apply W.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ j a pos t table Pol Hit X Y f _ _ _ E). Qed.
Print Assumptions signature.
