From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector Framing ClosedTarget RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOperandOwner RadixArgumentLayout RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module O:=RadixOperandOwner. Module L:=RadixArgumentLayout. Module W:=RadixBackendWire. Module P:=RadixOperandPorts.
Inductive role:Set:=File|ProofTerm|Skip.
Inductive atom:Set:=Sort|Global|Index.
Inductive action:Set:=Drop|Emit(k:atom)|Join(o:ClosedTarget.op)|Lambda|Apply|Cast|Use|Entry.
Definition program m t d:=match m,t,d with
 |File,entry,T.Three=>Entry
 |ProofTerm,eSort _,T.Zero=>Emit Sort|ProofTerm,eGlobal _,T.Zero=>Emit Global|ProofTerm,eVar _,T.Zero=>Emit Index
 |ProofTerm,ePi,T.Two=>Join prod_tag|ProofTerm,eLam,T.Three=>Lambda|ProofTerm,eApp,T.Four=>Apply|ProofTerm,eCast,T.Four=>Cast
 |ProofTerm,eUse _,T.One=>Use|_,_,_=>Drop end.
Lemma prog_load m s v d:program m(S.scope_tag(s,v))d=program m(F.tag_of s)d.
Proof. unfold S.scope_tag;cbn [fst snd];destruct(F.tag_of s);cbn [RecordCodec.load_arg];try destruct(NetAdd.number v=?0);destruct m,d;reflexivity. Qed.
Inductive cmd:Set:=Fetch(m:role)|Visit(m:role)|Wipe|Erase|Resume|Nil|Cons|Take(op:ClosedTarget.op)|Alias|App|Keep|
 Pop2(op:option ClosedTarget.op)|Build2(op:option ClosedTarget.op)|BuildApp|Save|Lit(k:atom)|Op(op:ClosedTarget.op)|Owner|End|Result.
Inductive symbol:Set:=Orig(k:O.symbol)|C(c:cmd).
Definition pos k:=match k with Orig s=>O.pos s|C(Fetch _)|C Wipe|C Nil|C Cons|C(Take _)|C Alias|C App|C Keep|
 C(Lit _)|C(Op _)|C Owner|C End|C Result=>true|_=>false end.
Definition aux k:=match k with Orig s=>O.aux s|C(Fetch _)|C Wipe|C Cons|C(Take _)|C Alias|C(Op _)|C Owner|C Result=>2
 |C(Visit _)|C Erase|C(Pop2 _)=>4|C Resume|C App|C Save=>3|C(Build2 _)|C BuildApp=>5|C Nil|C End=>0|_=>1 end.
Definition ar:=@var symbol nat.
Definition c {A:Set} k(xs:list(term symbol A)):=node(C k)xs.
Definition walk {A:Set} (todo vals comps o:term symbol A):=equation todo(c Resume[vals;comps;o]).
Definition jobs {A:Set} m(ts:list(term symbol A))(r:term symbol A):=fold_right(fun t rest=>c(Fetch m)[t;rest])r ts.
Definition wipe {A:Set}(w r:term symbol A):=c Wipe[w;r].
Definition push {A:Set}(x v:term symbol A):=c Cons[x;v].
Definition owner {A:Set}(id x:term symbol A):=c Owner[id;x].
Definition generate {A:Set} a (id v:term symbol A)(xs:list(term symbol A))(r vals comps o:term symbol A):=match a,xs with
 |Emit k,[]=>walk r(push(owner id(c(Lit k)[v]))vals)comps o
 |Join op,[l;t]=>walk(wipe v(jobs ProofTerm[l;t](c(Take op)[id;r])))vals comps o
 |Lambda,[l;ty;t]=>walk(wipe v(jobs ProofTerm[l](jobs Skip[ty](jobs ProofTerm[t](c(Take lam_tag)[id;r])))))vals comps o
 |Apply,[a;b;l;t]=>walk(wipe v(jobs Skip[a;b](jobs ProofTerm[l;t](c(Take app_tag)[id;r]))))vals comps o
 |Cast,[l;t;a;b]=>walk(wipe v(jobs ProofTerm[l;t](jobs Skip[a;b](c Alias[id;r]))))vals comps o
 |Use,[t]=>walk(jobs ProofTerm[t](c App[id;v;r]))vals comps o
 |Entry,[prev;t;ty]=>walk(wipe id(wipe v(jobs File[prev](jobs ProofTerm[t](jobs Skip[ty](c Keep[r]))))))vals comps o
 |_,_=>walk(wipe id(wipe v(jobs Skip xs r)))vals comps o end.
Definition step2 {A:Set} op(id l r vals comps todo o:term symbol A):=match op with
 |Some opr=>walk todo(push(owner id(c(Op opr)[l;r]))vals)comps o|None=>walk todo(push(owner id l)vals)(push r comps)o end.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Orig(O.C(O.Owned s d)),C(Visit m)=>let k:=T.width d in Some(generate(program m(F.tag_of s)d)(ar 0)(ar 1)(map ar(seq 2 k))
 (ar(k+2))(ar(k+3))(ar(k+4))(ar(k+5)))
 |C(Fetch m),C Resume=>Some(equation(ar 0)(c(Visit m)[ar 1;ar 2;ar 3;ar 4]))
 |C Wipe,C Resume=>Some(equation(ar 0)(c Erase[ar 1;ar 2;ar 3;ar 4]))
 |Orig(O.Keep P.End),C Erase=>Some(walk(ar 0)(ar 1)(ar 2)(ar 3))
 |Orig(O.Keep(P.Bit _)),C Erase=>Some(equation(ar 0)(c Erase[ar 1;ar 2;ar 3;ar 4]))
 |C(Take op),C Resume=>Some(equation(ar 2)(c(Pop2(Some op))[ar 0;ar 1;ar 3;ar 4]))
 |C Alias,C Resume=>Some(equation(ar 2)(c(Pop2 None)[ar 0;ar 1;ar 3;ar 4]))
 |C Cons,C(Pop2 op)=>Some(equation(ar 1)(c(Build2 op)[ar 2;ar 0;ar 3;ar 4;ar 5]))
 |C Cons,C(Build2 op)=>Some(step2 op(ar 2)(ar 0)(ar 3)(ar 1)(ar 5)(ar 4)(ar 6))
 |C App,C Resume=>Some(equation(ar 3)(c BuildApp[ar 0;ar 1;ar 2;ar 4;ar 5]))
 |C Cons,C BuildApp=>Some(walk(ar 4)(push(owner(ar 2)(c(Op app_tag)[c(Lit Global)[ar 3];ar 0]))(ar 1))(ar 5)(ar 6))
 |C Keep,C Resume=>Some(equation(ar 1)(c Save[ar 0;ar 2;ar 3]))
 |C Cons,C Save=>Some(walk(ar 2)(ar 1)(push(ar 0)(ar 3))(ar 4))
 |C End,C Resume=>Some(equation(c Result[ar 0;ar 1])(ar 2))|_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?9)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];try(destruct p,n;reflexivity);destruct p,n;try destruct k;try destruct c0;try reflexivity;
 repeat match goal with d:T.degree|-_=>destruct d|k:O.cmd|-_=>destruct k|p:P.symbol|-_=>destruct p|op:option _|-_=>destruct op end;
 try reflexivity;cbn [checked table];match goal with |-context[program ?m ?s ?d]=>destruct(program m s d) end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 9.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P0 N] F] B] A] Bnd];repeat split;auto using conservation,internal_ok. Qed.
Definition bytes {A:Set} bs:term symbol A:=rename Orig(O.bytes bs).
Definition source {A:Set} w i x:term symbol A:=rename Orig(O.owned w i x).
Definition item {A:Set} src(k:L.atom):term symbol A:=match k with L.Sort v=>c(Lit Sort)[bytes(digits src v)]|
 L.Global v=>c(Lit Global)[bytes(digits src v)]|L.Index v=>c(Lit Index)[bytes(digits src v)] end.
Fixpoint drawing {A:Set} w src e:term symbol A:=match e with L.Leaf k=>item src k|
 L.Fork op l r=>c(Op op)[drawing w src l;drawing w src r]|L.Owner i x=>owner(bytes(digits w i))(drawing w src x)end.
Fixpoint pile {A:Set} w src(es:list L.expr)(tl:term symbol A):=match es with []=>tl|u::xs=>push(drawing w src u)(pile w src xs tl)end.
Lemma erased {A:Set} bs(todo vals comps o:term symbol A):W.path pos table(walk(wipe(bytes bs)todo)vals comps o)(2+length bs)(2+length bs)(walk todo vals comps o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|]. induction bs;[apply W.one,W.firing;reflexivity|cbn [length];eapply W.step with(v:=1);[apply W.firing;reflexivity|exact IHbs]]. Qed.
Definition visit {A:Set} m w i x(r vals comps o:term symbol A):=equation(source w i x)(c(Visit m)[r;vals;comps;o]).
Definition run {A:Set} m w i x(r vals comps o:term symbol A):=walk(c(Fetch m)[source w i x;r])vals comps o.
Lemma fetch {A:Set} m w i x(r vals comps o:term symbol A):W.hit pos table(run m w i x r vals comps o)1(visit m w i x r vals comps o).
Proof. apply W.firing;reflexivity. Qed.
Definition children {A:Set} w i (x:ast):list(term symbol A):=match x with N0 _ _=>[]|N1 _ _ a=>[source w(S i)a]
 |N2 _ _ a b=>[source w(S i)a;source w(S i+O.Bounds.nodes a)b]
 |N3 _ _ a b d=>[source w(S i)a;source w(S i+O.Bounds.nodes a)b;source w(S i+O.Bounds.nodes a+O.Bounds.nodes b)d]
 |N4 _ _ a b d e=>[source w(S i)a;source w(S i+O.Bounds.nodes a)b;source w(S i+O.Bounds.nodes a+O.Bounds.nodes b)d;source w(S i+O.Bounds.nodes a+O.Bounds.nodes b+O.Bounds.nodes d)e]end.
Lemma enter {A:Set} m w i x(r v cs o:term symbol A):W.path pos table(run m w i x r v cs o)2 2
 (generate(program m(F.tag_of(O.tagid x))(O.degree x))(bytes(digits w i))(bytes(arg x))(children w i x)r v cs o).
Proof. eapply W.step with(v:=1);[apply fetch|];destruct x;apply W.one,W.firing;
 unfold source;cbn [O.owned];unfold O.row,O.ctl,c;cbn [encounter table pos O.pos rename map sub_graph sub_term O.tagid O.degree];match goal with |-context[program ?m ?s ?d]=>destruct(program m s d) end;reflexivity. Qed.
Lemma erase_id {A:Set} w i(todo vals comps o:term symbol A):W.path pos table(walk(wipe(bytes(digits w i))todo)vals comps o)(2+w)(2+w)(walk todo vals comps o).
Proof. pose proof(@erased A(digits w i)todo vals comps o)as R;now rewrite digits_length in R. Qed.
Fixpoint drop_fee w x:=2+((2+w)+((2+length(arg x))+match x with N0 _ _=>0|N1 _ _ a=>drop_fee w a+0|
 N2 _ _ a b=>drop_fee w a+(drop_fee w b+0)|N3 _ _ a b d=>drop_fee w a+(drop_fee w b+(drop_fee w d+0))|
 N4 _ _ a b d e=>drop_fee w a+(drop_fee w b+(drop_fee w d+(drop_fee w e+0)))end)).
Theorem discard {A:Set} w x:forall i(r v cs o:term symbol A),W.path pos table(run Skip w i x r v cs o)(drop_fee w x)(drop_fee w x)(walk r v cs o).
Proof. induction x;intros;cbn [drop_fee]. all:eapply W.link;[apply enter|].
 all:eapply W.link;[apply erase_id|];eapply W.link;[apply erased|].
 all:repeat first[constructor 1|eapply W.link;[first[apply IHx|apply IHx1|apply IHx2|apply IHx3|apply IHx4]|]].
Qed.
Definition budget w s x:=(w+s+10)*O.Bounds.nodes x.
Lemma drop_limit {A:Set} w s x:T.width_ok s(@RadixOperandForest.drawing A x)->drop_fee w x<=budget w s x.
Proof. induction x;cbn [RadixOperandForest.drawing];rewrite T.width_make;intros [Sz Kids];
 repeat match goal with K:Forall _ (_::_)|-_=>inversion K;subst;clear K end;
 repeat match goal with H:?X->_ ,G:?X|-_=>specialize(H G)end;
 unfold budget,O.Bounds.nodes in *;cbn [logical CompactRecords.nodes drop_fee arg]in *;rewrite ?Nat.mul_succ_r,?Nat.mul_1_r;
 repeat rewrite Nat.mul_add_distr_l;lia. Qed.
Lemma atom_return {A:Set} k id p(r v cs o:term symbol A):
 W.path pos table(generate(Emit k)id p[]r v cs o)0 0(walk r(push(owner id(c(Lit k)[p]))v)cs o).
Proof. constructor. Qed.
Lemma combine {A:Set} op id l right(r v cs o:term symbol A):
 W.path pos table(walk(c(Take op)[id;r])(push right(push l v))cs o)3 3(walk r(push(owner id(c(Op op)[l;right]))v)cs o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Lemma alias {A:Set} id l right(r v cs o:term symbol A):
 W.path pos table(walk(c Alias[id;r])(push right(push l v))cs o)3 3(walk r(push(owner id l)v)(push right cs)o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Lemma use {A:Set} id num t(r v cs o:term symbol A):W.path pos table(walk(c App[id;num;r])(push t v)cs o)2 2
 (walk r(push(owner id(c(Op app_tag)[c(Lit Global)[num];t]))v)cs o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Lemma save {A:Set} t(r v cs o:term symbol A):W.path pos table(walk(c Keep[r])(push t v)cs o)2 2(walk r v(push t cs)o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Print Assumptions discard.
