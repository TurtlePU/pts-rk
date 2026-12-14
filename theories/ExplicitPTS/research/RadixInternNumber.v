From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMPortSignature RAMPortGraph RAMPortInjection RAMPortGraft
 NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixInternScan RadixInternPorts RadixRAMTrie RadixBackendWire RadixBackendFrame.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module S:=RadixInternScan.
Module P:=RadixInternPorts.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Walk|Save|Count|Carry|Counted|Numbered|First|Second(b:bool)|Discard|Ready.
Inductive label:Set:=K(s:S.label)|C(c:cmd).
Definition pos k:=match k with K s=>S.pos s|C Counted=>true|_=>false end.
Definition aux k:=match k with K s=>S.aux s|C Walk=>3|C Save=>4|C Count|C Carry|C Counted|C Discard=>1
 |C Numbered|C First|C(Second _)=>5|C Ready=>2 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(K(S.K s))xs.
Definition sc {A:Set} s(xs:list(term label A)):=node(K(S.C s))xs.
Definition v:=@var label nat.
Definition walk {A:Set}(xs count acc o:term label A):=equation xs(c Walk[count;acc;o]).
Definition table(p n:label):option(graph label nat):=match p,n with
 |K s,K z=>option_map(place K)(S.table s z)
 |K(S.C S.Nil),C Walk=>Some(equation(v 0)(k P.Drop[c Ready[v 1;v 2]]))
 |K(S.K P.Done),C Ready=>Some(equation(v 0)(sc S.Scan[k P.Empty[];sc S.Nil[];sc S.Nil[];v 1]))
 |K(S.C S.Cons),C Walk=>Some(equation(v 2)(k P.Copy[c Save[v 0;v 1;v 3;v 4]]))
 |K(S.K P.Twins),C Save=>Some(equation(v 0)(c Count[c Numbered[v 2;v 1;v 3;v 4;v 5]]))
 |K(S.K P.End),C Count=>Some(equation(c Counted[k P.End[]])(v 0))
 |K(S.K(P.Bit false)),C Count=>Some(equation(c Counted[k(P.Bit true)[v 0]])(v 1))
 |K(S.K(P.Bit true)),C Count=>Some(equation(v 0)(c Count[c Carry[v 1]]))
 |C Counted,C Carry=>Some(equation(c Counted[k(P.Bit false)[v 0]])(v 1))
 |C Counted,C Numbered=>Some(equation(v 1)(c First[v 2;v 0;v 3;v 4;v 5]))
 |K(S.K(P.Bit b)),C First=>Some(equation(v 0)(c(Second b)[v 1;v 2;v 3;v 4;v 5]))
 |K(S.K(P.Bit b)),C(Second a)=>Some(walk(v 3)(v 2)(sc(S.Cell(a&&b))[k(P.Bit a)[k(P.Bit b)[v 0]];v 1;v 4])(v 5))
 |_,_=>None end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(S.table p n).
Proof. destruct p as[p|p];destruct p;try destruct b;reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?6)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[[p|p]|p],n as[[n|n]|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 6.
Proof. intros p n g E;pose proof(local p n)as H;destruct p as[p|p],n as[n|n].
 { rewrite inherited in E;destruct(S.table p n)as[z|]eqn:R;try discriminate;inversion E;subst.
   eapply embedded;[exact(fun _=>eq_refl)|exact(fun _=>eq_refl)|apply S.signature|exact R]. }
 all:cbn [checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P0 N] F] B] G] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition word {A:Set} bs:=rename K(@S.word A bs).
Definition words {A:Set} xs:=rename K(@S.words A xs).
Definition tape {A:Set} xs:=rename K(@S.stream A xs).
Lemma ground {A B:Set} bs(f:A->term label B):sub_term f(rename K(@S.word A bs))=word bs.
Proof. induction bs;[reflexivity|change(k(P.Bit a)[sub_term f(rename K(S.word bs))]=k(P.Bit a)[word bs]);now rewrite IHbs]. Qed.
Lemma copy {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(k P.Copy[o]))(1+2*length bs)(1+2*length bs)
 (equation(k P.Twins[word bs;word bs])o).
Proof. pose proof(@S.clone unit bs(var tt))as Q;pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)S.pos pos S.table table(fun _=>eq_refl)inherited _ _ _ _ Q)as G.
 cbn[graft place S.k rename sub_graph sub_term map]in G;now rewrite !ground in G. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma drop {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(k P.Drop[o]))(S(length bs))(S(length bs))(equation(k P.Done[])o).
Proof. revert o;induction bs as [|[|] bs IH];intro o;[fire| |];eapply W.step with(v:=1);[apply W.firing;reflexivity|apply IH|apply W.firing;reflexivity|apply IH]. Qed.
Fixpoint inc bs:=match bs with []=>[]|true::tl=>false::inc tl|false::tl=>true::tl end.
Lemma inc_length bs:length(inc bs)=length bs.
Proof. induction bs as[|[|] tl IH];cbn;auto. Qed.
Lemma inc_value bs:S(number bs)<2^length bs->number(inc bs)=S(number bs).
Proof. induction bs as[|[|]bs IH];cbn[inc number length Nat.pow Nat.b2n];intros;try lia.
Qed.
Lemma inc_digits f p:S p<2^f->inc(digits f p)=digits f(S p).
Proof. intro B;apply RadixRAMTrie.digits_unique;[now rewrite inc_length,!digits_length|].
 assert(V:number(digits f p)=p)by(apply digits_number;lia). rewrite inc_value;[now rewrite V,digits_number|now rewrite V,digits_length]. Qed.
Lemma count {A:Set} bs(o:term label A):exists d,W.path pos table(equation(word bs)(c Count[o]))d d(equation(c Counted[word(inc bs)])o)/\d<=2*length bs+1.
Proof. revert o;induction bs as[|[|]tl IH];intro o.
 - exists 1;split;[fire|lia].
 - destruct(IH(c Carry[o]))as[d[Run D]];exists(1+(d+1));split;[step1;eapply W.link;[exact Run|fire]|cbn[length];lia].
 - exists 1;split;[fire|cbn[length];lia].
Qed.
Definition kind(bs:list bool):=match bs with a::b::_=>a&&b|_=>false end.
Definition row f p bs:=S.Token(kind bs)bs(digits f p).
Fixpoint reverse_words f p xs acc:=match xs with []=>acc|x::tl=>reverse_words f(S p)tl(row f p x::acc)end.
Definition start {A:Set} f p xs acc(o:term label A):=walk(words xs)(word(digits f p))(tape acc)o.
Definition launch {A:Set} xs(o:term label A):=equation(tape xs)(sc S.Scan[k P.Empty[];sc S.Nil[];sc S.Nil[];o]).
Theorem number {A:Set} f xs:Forall(fun x:list bool=>2<=length x)xs->forall p acc(o:term label A),
 p+length xs<2^f->exists d,W.path pos table(start f p xs acc o)d d(launch(reverse_words f p xs acc)o) /\
 d<=(4*f+7)*length xs+f+3.
Proof.
 induction 1 as [|a xs L All IH];intros p acc o Cap.
 - eexists;split;[step1;eapply W.link;[apply drop|fire]|rewrite digits_length;cbn[length];lia].
 - destruct a as[|a[|b tail]];cbn[length]in L;try lia.
   destruct(IH(S p)(row f p(a::b::tail)::acc)o ltac:(cbn[length]in Cap;lia))as[d[Run D]].
   destruct(@count A(digits f p)(c Numbered[word(a::b::tail);word(digits f p);words xs;tape acc;o]))as[e[Go E]].
   rewrite inc_digits in Go by(cbn[length]in Cap;lia).
   exists(1+((1+2*length(digits f p))+(1+(e+(1+(1+(1+d)))))));split.
   + step1;eapply W.link;[apply copy|];step1;eapply W.link;[exact Go|];step1;destruct a,b. all:step1;eapply W.link;[fire|exact Run].
   + rewrite digits_length in E|-*;cbn[length];rewrite Nat.mul_succ_r;lia.
Qed.
Print Assumptions number.
Print Assumptions signature.
