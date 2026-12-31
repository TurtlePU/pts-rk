From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixCompactWidthHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive command:Set:=Jobs|Finish|TakePast|TakeFront|TakeSaved.
Section Release.
Variable b:nat.
Inductive label:Set:=Old(s:RadixCompactWidthHost.label b)|C(k:command).
Definition pos k:=match k with Old s=>RadixCompactWidthHost.pos s|C Jobs=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixCompactWidthHost.aux s|C Jobs=>1|C Finish|C TakePast=>3|C TakeFront=>6|C TakeSaved=>9 end.
Definition park s:=Old(@RadixCompactWidthHost.base b(@RadixParkHost.park b s)).
Definition final s:=Old(@RadixCompactWidthHost.base b(@RadixParkHost.old b s)).
Definition resolver s:=final(@RadixFinalPorts.resolve b s).
Definition c {A:Set} k(xs:list(term label A)):=node(C k)xs.
Definition p {A:Set} k(xs:list(term label A)):=node(park(RadixParkPorts.C k))xs.
Definition pair {A:Set}(x y:term label A):=node(park(RadixParkPorts.S RadixParkPorts.GarbagePair))[x;y].
Definition v:=@var label nat.
Definition next {A:Set}(jobs l r marker gauge pr tok coord rw archive assoc nil out:term label A):=
 equation(node(resolver(RadixResolvePorts.In(RadixResolvePorts.Guard true)))[jobs])
 (node(resolver(RadixResolvePorts.C RadixResolvePorts.Next))[l;r;marker;gauge;node(final(@RadixFinalPorts.C b RadixFinalPorts.Resume))[pr;tok;coord;rw;pair archive(pair assoc nil);out]]).
Inductive event:Set:=Batch|Prior|Program|Saved.
Definition agent e:=match e with Batch=>C Jobs|Prior=>park(RadixParkPorts.C RadixParkPorts.Past)
 |Program=>park(RadixParkPorts.C RadixParkPorts.Front)|Saved=>park(RadixParkPorts.C RadixParkPorts.Resume)end.
Definition view (x:label):=match x with C Jobs=>Some Batch|Old(RadixPortUnion.Left(RadixPortUnion.Right(RadixParkPorts.C RadixParkPorts.Past)))=>Some Prior
 |Old(RadixPortUnion.Left(RadixPortUnion.Right(RadixParkPorts.C RadixParkPorts.Front)))=>Some Program
 |Old(RadixPortUnion.Left(RadixPortUnion.Right(RadixParkPorts.C RadixParkPorts.Resume)))=>Some Saved|_=>None end.
Lemma known x e:view x=Some e->agent e=x.
Proof. unfold view;repeat lazymatch goal with |-context[match ?t with _=>_ end]=>destruct t;try discriminate end;intros E;now injection E as <-. Qed.
Definition row e n:option(graph label nat):=match e,n with
 |Batch,Finish=>Some(equation(v 1)(c TakePast[v 0;v 2;v 3]))
 |Prior,TakePast=>Some(equation(v 5)(c TakeFront[v 4;v 0;v 1;v 2;v 3;v 6]))
 |Program,TakeFront=>Some(equation(v 9)(c TakeSaved[v 4;v 5;v 6;v 7;v 8;v 0;v 1;v 2;v 3]))
 |Saved,TakeSaved=>Some(next(v 4)(v 5)(v 6)(v 8)(v 7)(v 9)(v 12)(v 10)(v 11)(v 0)(v 1)(v 3)(v 2))
 |_,_=>None end.
Definition table x y:=match y with Old t=>match x with Old s=>option_map(place Old)(RadixCompactWidthHost.table s t)|_=>None end
 |C k=>match view x with Some e=>row e k|_=>None end end.
Lemma checked e n:match row e n with Some g=>pos(agent e)&&negb(pos(C n))&&conserved(free_names g)(seq 0(aux(agent e)+aux(C n)))&&bound_ok g&&graph_arity aux g&&(size g<=?24)|_=>true end=true.
Proof. destruct e,n;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros x [s|n]g H.
 - destruct x as[x|c0];try discriminate;cbn [table]in H;destruct(RadixCompactWidthHost.table x s)as[z|]eqn:E;try discriminate;injection H as <-;exact(@embedded _ _ Old _ _ _ _ _ _ _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)(@RadixCompactWidthHost.signature b)E).
 - change(match view x with Some e=>row e n|None=>None end=Some g)in H;destruct(view x)as[e|]eqn:E;try discriminate;rewrite <-(known x E);pose proof(checked e n)as OK;rewrite H in OK;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in OK;destruct OK as[[[[[P N] F] B] Ar] Size];repeat split;try assumption;auto using conservation,internal_ok;eapply Nat.le_trans;[exact Size|lia]. Qed.
Theorem release {A:Set}(jobs l r gauge marker pr coord rw tok archive assoc out nil:term label A):
 RadixBackendWire.path pos table(equation(c Jobs[jobs])(c Finish[p RadixParkPorts.Past[l;r;gauge;marker];p RadixParkPorts.Front[pr;coord;rw;tok];p RadixParkPorts.Resume[archive;assoc;out;nil]]))4 4
 (next jobs l r marker gauge pr tok coord rw archive assoc nil out).
Proof. do 3(eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|]);apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
End Release.
Print Assumptions release.
