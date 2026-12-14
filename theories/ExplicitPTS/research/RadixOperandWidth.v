From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetWords RAMPortGraph RAMPortInjection RAMPortGraft RAMPortFusion PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandClassHost RadixOperandClasses.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendRelocate RadixBackendSyntax RadixOperandInstall RadixOperandPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module C0:=RadixOperandClassHost.
Module I:=RadixOperandInstall. Module T:=RadixBackendSyntax. Module Rel:=RadixBackendRelocate. Module R:=RadixBackendRecord.
Inductive cmd:Set:=Begin|Root(m:bool)|Zero|Back(b:bool)|Twin|Seal(m:bool)(s:R.small)(d:T.degree).
Inductive label:Set:=Old(k:C0.label)|C(c:cmd).
Definition pos k:=match k with Old s=>C0.pos s|C Twin=>true|_=>false end.
Definition aux k:=match k with Old s=>C0.aux s|C Twin=>2|C(Root _)=>3|C(Seal _ _ d)=>T.width d+3|_=>1 end.
Definition old(s:H.label):=Old(Input s).
Definition data s:=old(F.data s).
Definition syn s d:=old(F.syntax(T.New(T.Syntax s d))).
Definition e:=old(C0.name C0.End).
Definition bit b:=old(C0.name(C0.Bit b)).
Definition ready m:=data(Rel.New(Rel.Ready m)).
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition v:=@var label nat.
Inductive shape:Set:=End|Bit(b:bool)|Ready(m:bool)|Syn(s:R.small)(d:T.degree).
Definition identify s:=match s with
 |Input(H.Core(H.Q.Old(I.Old(Rel.New(Rel.Ready m)))))=>Some(Ready m)
 |Input(H.Core(H.Q.Old x))=>match I.view x with Some(H.P.Syn z d)=>Some(Syn z d)
   |Some H.P.End=>Some End|Some(H.P.Bit b)=>Some(Bit b)|_=>None end
 |_=>None end.
Definition image s:=match s with End=>Input(C0.name C0.End)|Bit b=>Input(C0.name(C0.Bit b))|Syn s d=>Input(F.syntax(T.New(T.Syntax s d)))
 |Ready m=>Input(F.data(Rel.New(Rel.Ready m)))end.
Lemma reflect s:identify(image s)=Some s.
Proof. destruct s;reflexivity. Qed.
Lemma known s z:identify s=Some z->image z=s.
Proof. destruct s as[h|h|h];try discriminate;destruct h as[q|q|q|q|q];try discriminate;destruct q as [x|x|x];try discriminate.
 destruct x as[x|x];[destruct x as[x|x];[|destruct x;try discriminate;intro E;injection E as <-;reflexivity]|destruct x;discriminate].
 change(match I.view(I.Old(Rel.Old x))with Some(H.P.Syn z d)=>Some(Syn z d)|Some H.P.End=>Some End|Some(H.P.Bit b)=>Some(Bit b)|_=>None end=Some z->image z=Input(H.Core(H.Q.Old(I.Old(Rel.Old x))))).
 destruct(I.view(I.Old(Rel.Old x)))as[y|]eqn:Y;try discriminate;destruct y;try discriminate;intro E;injection E as <-;
 exact(f_equal(fun z=>Input(H.Core(H.Q.Old z)))(I.faithful _ Y)).
Qed.
Definition configure {A:Set} m(z pt h b o:term label A):=equation(node(ready m)[pt;h;b])
 (node(old(H.Core(H.Q.Local H.Q.Start)))[node(old(H.New H.Config))[node(bit false)[node(bit false)[node(bit false)[z]]];o]]).
Definition external p n:option(graph label nat):=match p,n with
 |Ready m,Begin=>Some(equation(v 0)(c(Root m)[v 1;v 2;v 3]))
 |End,Begin=>Some(equation(node e[])(v 0))
 |Syn s d,Root m=>Some(equation(v 0)(c Zero[c(Seal m s d)(map v(seq 1(T.width d+3)))]))
 |End,Zero=>Some(equation(c Twin[node e[];node e[]])(v 0))
 |Bit b,Zero=>Some(equation(v 0)(c Zero[c(Back b)[v 1]]))
 |_,_=>None end.
Definition owned p n:option(graph label nat):=match p,n with
 |Twin,Back b=>Some(equation(c Twin[node(bit b)[v 0];node(bit false)[v 1]])(v 2))
 |Twin,Seal m s d=>let n:=T.width d in Some(configure m(v 1)(node(syn s d)(v 0::map v(seq 2 n)))(v(2+n))(v(3+n))(v(4+n)))
 |_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Old s,Old t=>option_map(place Old)(C0.table s t)
 |Old s,C t=>match identify s with Some z=>external z t|None=>None end
 |C p,C n=>owned p n|_,_=>None end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(C0.table p n).
Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)end.
Lemma good_external p n:checked(Old(image p))(C n)(external p n)=true.
Proof. destruct p,n;try destruct d;try destruct d0;reflexivity. Qed.
Lemma good_owned p n:checked(C p)(C n)(owned p n)=true.
Proof. destruct p,n;try destruct d;try destruct d0;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p][n|n]g E;try discriminate.
 - rewrite inherited in E;destruct(C0.table p n)as[z|]eqn:G;try discriminate;injection E as <-.
   exact(@embedded _ _ Old C0.pos pos C0.aux aux C0.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)C0.signature G).
 - unfold table in E;destruct(identify p)as[z|]eqn:G;try discriminate;rewrite <-(known _ G).
   pose proof(good_external z n)as B;unfold checked in B;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in B.
   destruct B as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
 - pose proof(good_owned p n)as B;change(owned p n=Some g)in E;unfold checked in B;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in B.
   destruct B as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition field {A:Set} bs:=rename Old(@src A bs).
Lemma zeros {A:Set} bs(o:term label A):W.path pos table(equation(field bs)(c Zero[o]))(1+2*length bs)(1+2*length bs)
 (equation(c Twin[field bs;field(repeat false(length bs))])o).
Proof. revert o;induction bs as [|b bs IH];intro o.
 - apply W.one,W.firing;reflexivity.
 - replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply IH|apply W.one,W.firing;reflexivity].
Qed.
Definition from_syntax s:=old(F.syntax s).
Definition initial {A:Set} m pt(h bank o:term label A):=equation(node(ready m)[rename from_syntax pt;h;bank])(c Begin[o]).
Definition parsed {A:Set} m pt(h bank o:term label A)w:=equation(node(ready m)[rename from_syntax pt;h;bank])
 (node(old(H.Core(H.Q.Local H.Q.Start)))[node(old(H.New H.Config))[field(digits w 0);o]]).
Lemma native_field {A:Set} bs:rename from_syntax(@T.word A bs)=field bs.
Proof. induction bs;[reflexivity|change(@node label A (bit a)[rename from_syntax(T.word bs)]=node(bit a)[field bs]);now rewrite IHbs]. Qed.
Theorem width {A:Set} m pt x w(h bank o:term label A):T.represents pt x->T.width_ok w pt->
 W.path pos table(initial m pt h bank o)(1+(1+((1+2*w)+1)))(1+(1+((1+2*w)+1)))(parsed m pt h bank o(S(S(S w)))).
Proof.
 intros Rep Fit;destruct Rep;apply T.width_make in Fit as[L All];subst w;
 unfold initial,parsed,T.make;cbn [rename map];rewrite native_field.
 all:eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|];
 eapply W.link;[apply zeros|];rewrite RadixOperandClasses.zeros;apply W.one,W.firing;reflexivity.
Qed.
Print Assumptions width.
Print Assumptions signature.
