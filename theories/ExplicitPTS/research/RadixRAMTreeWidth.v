From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryRawHost RadixOrdinaryFinalHost RadixOrdinaryHost RadixPoolWidth RadixOperandWidth RadixPoolHost RadixPoolSteps RadixPoolFlow RadixOperandClasses RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive label:Set:=Old(k:RadixOrdinaryRawHost.label)|C(cmd:RadixOperandWidth.cmd).
Definition pos k:=match k with Old s=>RadixOrdinaryRawHost.pos s|C c=>RadixOperandWidth.pos(RadixOperandWidth.C c)end.
Definition aux k:=match k with Old s=>RadixOrdinaryRawHost.aux s|C c=>RadixOperandWidth.aux(RadixOperandWidth.C c)end.
Definition prep s:=Old(RadixOrdinaryRawHost.before(RadixOrdinaryFinalHost.Prep s)).
Definition pool s:=prep(RadixOrdinaryHost.K s).
Definition old s:=pool(RadixPoolHost.fromA(RadixArgumentHost.Core s)).
Definition data s:=old(RadixOperandTokenFlow.data s).
Definition syn s d:=old(RadixOperandTokenFlow.syntax(RadixBackendSyntax.New(RadixBackendSyntax.Syntax s d))).
Definition e:=old(RadixOperandClassHost.name RadixOperandClassHost.End).
Definition bit b:=old(RadixOperandClassHost.name(RadixOperandClassHost.Bit b)).
Definition ready m:=data(RadixBackendRelocate.New(RadixBackendRelocate.Ready m)).
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition v:=@var label nat.
Local Arguments RadixPoolMerge.L {_ _} _.
Definition identify k:=match k with RadixOrdinaryRawHost.K(RadixPoolMerge.L(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K s)))=>RadixPoolWidth.identify s|_=>None end.
Definition image s:=match s with RadixOperandWidth.End=>e|RadixOperandWidth.Bit b=>bit b|RadixOperandWidth.Syn s d=>syn s d|RadixOperandWidth.Ready m=>ready m end.
Lemma known k z:identify k=Some z->image z=Old k.
Proof. destruct k as[[x|x]| | | | |];try discriminate;destruct x as[y|y|];try discriminate;destruct y as[s|s|s];try discriminate;intro E;pose proof(@RadixPoolWidth.known _ z E)as H;destruct z;injection H as <-;reflexivity. Qed.
Definition configured {A:Set} m(z pt h b o:term label A):=equation(node(ready m)[pt;h;b])
 (node(prep(RadixOrdinaryHost.C RadixOrdinaryHost.Launch))[node(bit false)[node(bit false)[node(bit false)[z]]];o]).
Definition external p n:option(graph label nat):=match p,n with
 |RadixOperandWidth.Ready m,RadixOperandWidth.Begin=>Some(equation(v 0)(c(RadixOperandWidth.Root m)[v 1;v 2;v 3]))
 |RadixOperandWidth.End,RadixOperandWidth.Begin=>Some(equation(node e[])(v 0))
 |RadixOperandWidth.Syn s d,RadixOperandWidth.Root m=>Some(equation(v 0)(c RadixOperandWidth.Zero[c(RadixOperandWidth.Seal m s d)(map v(seq 1(RadixBackendSyntax.width d+3)))]))
 |RadixOperandWidth.End,RadixOperandWidth.Zero=>Some(equation(c RadixOperandWidth.Twin[node e[];node e[]])(v 0))
 |RadixOperandWidth.Bit a,RadixOperandWidth.Zero=>Some(equation(v 0)(c RadixOperandWidth.Zero[c(RadixOperandWidth.Back a)[v 1]]))
 |_,_=>None end.
Definition owned p n:option(graph label nat):=match p,n with
 |RadixOperandWidth.Twin,RadixOperandWidth.Back a=>Some(equation(c RadixOperandWidth.Twin[node(bit a)[v 0];node(bit false)[v 1]])(v 2))
 |RadixOperandWidth.Twin,RadixOperandWidth.Seal m s d=>let n:=RadixBackendSyntax.width d in Some(configured m(v 1)(node(syn s d)(v 0::map v(seq 2 n)))(v(2+n))(v(3+n))(v(4+n)))
 |_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Old s,Old t=>option_map(place Old)(RadixOrdinaryRawHost.table s t)
 |Old s,C t=>match identify s with Some z=>external z t|None=>None end|C p,C n=>owned p n|_,_=>None end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixOrdinaryRawHost.table p n). Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma validated p n z g:checked p n z=true->z=Some g->valid p n g.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L M] V] B] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma external_ok p n:checked(image p)(C n)(external p n)=true. Proof. destruct p,n;try destruct d;try destruct d0;reflexivity. Qed.
Lemma owned_ok p n:checked(C p)(C n)(owned p n)=true. Proof. destruct p,n;try destruct d;try destruct d0;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p][n|n]g E;try discriminate.
 - rewrite inherited in E;destruct(RadixOrdinaryRawHost.table p n)as[z|]eqn:F;try discriminate;injection E as <-;
   exact(@embedded _ _ Old RadixOrdinaryRawHost.pos pos RadixOrdinaryRawHost.aux aux RadixOrdinaryRawHost.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryRawHost.signature F).
 - unfold table in E;destruct(identify p)as[z|]eqn:P;try discriminate;rewrite <-(known _ P);exact(@validated _ _ _ _ (external_ok z n)E).
 - exact(@validated _ _ _ _ (owned_ok p n)E). Qed.
Definition field {A:Set} bs:=rename pool(@RadixPoolSteps.bytes A bs).
Lemma zeros {A:Set} bs(o:term label A):RadixBackendWire.path pos table(equation(field bs)(c RadixOperandWidth.Zero[o]))(1+2*length bs)(1+2*length bs)
 (equation(c RadixOperandWidth.Twin[field bs;field(repeat false(length bs))])o).
Proof. revert o;induction bs as [|b bs IH];intro o.
 - apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
 - replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
   eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply IH|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
Qed.
Definition from_syntax s:=pool(RadixPoolSteps.syntax s).
Definition initial {A:Set} m pt(h bank o:term label A):=equation(node(ready m)[rename from_syntax pt;h;bank])(c RadixOperandWidth.Begin[o]).
Definition parsed {A:Set} m pt(h bank o:term label A)w:=equation(node(ready m)[rename from_syntax pt;h;bank])
 (node(prep(RadixOrdinaryHost.C RadixOrdinaryHost.Launch))[field(digits w 0);o]).
Lemma native_field {A:Set} bs:rename from_syntax(@RadixBackendSyntax.word A bs)=field bs.
Proof. induction bs;[reflexivity|change(@node label A (bit a)[rename from_syntax(RadixBackendSyntax.word bs)]=node(bit a)[field bs]);now rewrite IHbs]. Qed.
Theorem width {A:Set} m pt x w(h bank o:term label A):RadixBackendSyntax.represents pt x->RadixBackendSyntax.width_ok w pt->
 RadixBackendWire.path pos table(initial m pt h bank o)(1+(1+((1+2*w)+1)))(1+(1+((1+2*w)+1)))(parsed m pt h bank o(S(S(S w)))).
Proof. intros Rep Fit;destruct Rep;apply RadixBackendSyntax.width_make in Fit as[L All];subst w;
 unfold initial,parsed,RadixBackendSyntax.make;cbn [rename map];rewrite native_field.
 all:eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];
 eapply RadixBackendWire.link;[apply zeros|];rewrite RadixOperandClasses.zeros;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Print Assumptions width.
