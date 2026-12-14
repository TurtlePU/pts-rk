From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryPorts RadixPoolHost RadixArgumentHost RadixJointInput RadixPoolSteps RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctrl:Set:=Launch|Fork0(m:bool)|Fork1|Hold(m:bool)|Numbers|Count1|Projected|Again|Count2|Prepare|Saved.
Inductive label:Set:=K(s:RadixPoolHost.label)|P(d:RadixOrdinaryPorts.cmd)|C(c:ctrl).
Definition ars s:=K(RadixPoolHost.fromA s).
Definition native s:=ars(RadixArgumentHost.fromA s).
Definition installed s:=match s with RadixOrdinaryPorts.K a=>native a|RadixOrdinaryPorts.New c=>P c end.
Definition view s:=match s with P c=>Some(RadixOrdinaryPorts.New c)
 |K(RadixPoolHost.K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input a))))=>option_map RadixOrdinaryPorts.K(RadixArgumentHost.viewA a)|_=>None end.
Definition pos s:=match s with K k=>RadixPoolHost.pos k|P c=>RadixOrdinaryPorts.pos(RadixOrdinaryPorts.New c)|_=>false end.
Definition aux s:=match s with K k=>RadixPoolHost.aux k|P c=>RadixOrdinaryPorts.aux(RadixOrdinaryPorts.New c)
 |C Launch|C Fork1=>2|C(Fork0 _)|C(Hold _)|C Projected|C Again|C Count2=>4|C Numbers|C Count1=>3|C Prepare=>5|C Saved=>2 end.
Definition v:=@var label nat.
Definition cc {U:Set} k(xs:list(term label U)):=node(C k)xs.
Definition proj {U:Set} k(xs:list(term label U)):=node(P k)xs.
Definition a {U:Set} k(xs:list(term label U)):=node(ars k)xs.
Definition num {U:Set} k(xs:list(term label U)):=a(RadixArgumentHost.Num k)xs.
Definition shape {U:Set} k(xs:list(term label U)):=a(RadixArgumentHost.Shape k)xs.
Definition cp {U:Set} k(xs:list(term label U)):=a(RadixPoolHost.clone k)xs.
Definition rules e n:option(graph label nat):= match e,n with
 |RadixPoolHost.Relocated m,Launch=>Some(equation(v 0)(cp RadixOperandCopy.Clone[cc(Fork0 m)[v 1;v 2;v 3;v 4]]))
 |RadixPoolHost.ClonePair,Fork0 m=>Some(equation(v 0)(cp RadixOperandCopy.Clone[cc Fork1[v 4;cc(Hold m)[v 1;v 2;v 3;v 5]]]))
 |RadixPoolHost.ClonePair,Fork1=>Some(equation(v 2)(num(RadixOperandOwner.Tick false)[cc Numbers[v 0;v 1;v 3]]))
 |RadixPoolHost.Digits,Numbers=>Some(equation(v 2)(num RadixOperandOwner.Assign[v 0;cc Count1[v 3;v 1;v 4]]))
 |RadixPoolHost.Numbered,Count1=>Some(equation(v 0)(proj RadixOrdinaryPorts.Visit[cc Projected[v 2;v 1;v 3;v 4]]))
 |RadixPoolHost.Digits,Again=>Some(equation(v 3)(num RadixOperandOwner.Assign[v 0;cc Count2[v 2;v 4;v 1;v 5]]))
 |RadixPoolHost.Numbered,Count2=>Some(equation(v 4)(num(RadixOperandOwner.Tick false)[cc Prepare[v 2;v 0;v 3;v 1;v 5]]))
 |RadixPoolHost.Digits,Prepare=>Some(equation(shape(RadixArgumentMachine.Fetch RadixArgumentMachine.File)[v 3;shape RadixArgumentMachine.End[]])
 (shape RadixArgumentMachine.Resume[shape RadixArgumentMachine.Nil[];shape RadixArgumentMachine.Cons[v 2;shape RadixArgumentMachine.Nil[]];
 a(RadixArgumentHost.New RadixArgumentHost.Compiled)[v 0;v 1;v 5;a(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.Nil))[];cc Saved[v 4;v 6]]]))
 |_,_=>None end.
Definition after_proj:=equation(v 3)(num(RadixOperandOwner.Tick false)[cc Again[v 0;v 1;v 2;v 4]]).
Definition table(p n:label):option(graph label nat):=match n with
 |K y=>match p with K x=>option_map(place K)(RadixPoolHost.table x y)|_=>None end
 |P y=>match view p with Some x=>option_map(place installed)(RadixOrdinaryPorts.table x(RadixOrdinaryPorts.New y))|_=>None end
 |C q=>match p with K x=>match RadixPoolHost.incoming x with Some e=>rules e q|_=>None end
 |P RadixOrdinaryPorts.Done=>match q with Projected=>Some after_proj|_=>None end|_=>None end end.
Lemma inv x s:view x=Some s->installed s=x.
Proof. unfold view;destruct x as [x|x|x];try discriminate;[|intro E;now injection E as <-].
 destruct x as[x|x|x];try discriminate;destruct x as[x|x|x];try discriminate;destruct x as[x|x|x];try discriminate;destruct x as[x|x|x];try discriminate;
 destruct(RadixArgumentHost.viewA x)as[z|]eqn:E;try discriminate;intro H;injection H as <-;unfold installed,native,ars,RadixPoolHost.fromA;now rewrite(RadixArgumentHost.ainv _ E). Qed.
Lemma reflected s:view(installed s)=Some s. Proof. destruct s;[change(option_map RadixOrdinaryPorts.K(RadixArgumentHost.viewA(RadixArgumentHost.fromA s))=Some(RadixOrdinaryPorts.K s));now rewrite RadixArgumentHost.aref|reflexivity]. Qed.
Lemma pol s:pos(installed s)=RadixOrdinaryPorts.pos s. Proof. destruct s;[apply RadixArgumentHost.apol|reflexivity]. Qed.
Lemma ports s:aux(installed s)=RadixOrdinaryPorts.aux s. Proof. destruct s;[apply RadixArgumentHost.aaux|reflexivity]. Qed.
Lemma actual p n g:RadixOrdinaryPorts.table p n=Some g->table(installed p)(installed n)=Some(place installed g).
Proof. destruct n as[n|n];[intro E;unfold RadixOrdinaryPorts.table in E;repeat match type of E with context[match ?k with _=>_ end]=>is_var k;destruct k;try discriminate end;discriminate|].
 change(RadixOrdinaryPorts.table p(RadixOrdinaryPorts.New n)=Some g->match view(installed p)with Some x=>option_map(place installed)(RadixOrdinaryPorts.table x(RadixOrdinaryPorts.New n))|_=>None end=Some(place installed g)).
 rewrite reflected;intros ->;reflexivity. Qed.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Lemma okay p n z g:checked p n z=true->z=Some g->valid p n g.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] Q] B] A] S];repeat split;auto using conservation,internal_ok. Qed.
Lemma adapters e n:checked(K(RadixPoolHost.name e))(C n)(rules e n)=true. Proof. destruct e,n;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g E;destruct n as[n|n|n].
 - destruct p as[p|p|p];try discriminate;change(option_map(place K)(RadixPoolHost.table p n)=Some g)in E;destruct(RadixPoolHost.table p n)as[z|]eqn:Z;try discriminate;injection E as <-;apply(@embedded _ _ K _ _ _ _ _ _ _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)RadixPoolHost.signature Z).
 - change(match view p with Some x=>option_map(place installed)(RadixOrdinaryPorts.table x(RadixOrdinaryPorts.New n))|None=>None end=Some g)in E;
 destruct(view p)as[x|]eqn:T;try discriminate;destruct(RadixOrdinaryPorts.table x(RadixOrdinaryPorts.New n))as[z|]eqn:Z;try discriminate;injection E as <-;rewrite <-(inv _ T);
 destruct(@embedded _ _ installed _ _ _ _ _ _ _ _ _ pol ports RadixOrdinaryPorts.signature Z)as[Y[N[F[B[A S]]]]];repeat split;try assumption;lia.
 - destruct p as[p|p|p];try discriminate. + change(match RadixPoolHost.incoming p with Some e=>rules e n|_=>None end=Some g)in E;destruct(RadixPoolHost.incoming p)as[e|]eqn:T;try discriminate;rewrite <-(RadixPoolHost.incoming_inv _ T);exact(@okay _ _ _ _ (adapters e n)E).
   + destruct p,n;try discriminate;injection E as <-;apply(@okay _ _ (Some after_proj));reflexivity.
Qed.
Print Assumptions signature.
