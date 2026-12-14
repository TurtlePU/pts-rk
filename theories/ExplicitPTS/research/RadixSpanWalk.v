From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortInjection RAMPortGraft
 PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixSpanNumber RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module B:=RadixSpanNumber.
Module N:=RadixInternNumber.
Module S:=RadixInternScan.
Module P:=RadixInternPorts.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Walk|Save1(b:bool)|Save2(b:bool)|Found|Pull|DropCursor|Right|PopRight|Restore(b:bool)|Done|Range|Launch|Index|Hold|Located.
Inductive label:Set:=K(s:B.label)|C(s:cmd).
Definition pos k:=match k with K s=>B.pos s|C Done|C Range|C Located=>true|_=>false end.
Definition aux k:=match k with K s=>B.aux s|C Walk|C Done|C Hold=>4|C Located=>6|C(Save1 _)|C Found|C Pull|C Right=>6
 |C(Save2 _)|C DropCursor=>7|C PopRight=>5|C(Restore _)|C Range=>3|C Launch|C Index=>1 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(K(B.K(N.K(S.K s))))xs.
Definition sc {A:Set} s(xs:list(term label A)):=node(K(B.K(N.K(S.C s))))xs.
Definition v:=@var label nat.
Definition walk {A:Set} xs cur stack acc(o:term label A):=equation xs(c Walk[cur;stack;acc;o]).
Definition done_ {A:Set} xs cur stack acc(o:term label A):=equation(c Done[xs;cur;stack;acc])o.
Definition table(p n:label):option(graph label nat):=match n,p with
 |K n,K p=>option_map(place K)(B.table p n)
 |C Launch,K(B.C B.Numbered)=>Some(walk(v 0)(v 1)(sc S.Nil[])(sc S.Nil[])(v 2))
 |C Walk,K(B.K(N.K(S.C S.Nil)))=>Some(done_(sc S.Nil[])(v 0)(v 1)(v 2)(v 3))
 |C Walk,K(B.K(N.K(S.C(S.Cell b))))=>Some(equation(v 1)(k P.Copy[c(Save1 b)[v 0;v 2;v 3;v 4;v 5;v 6]]))
 |C(Save1 b),K(B.K(N.K(S.K P.Twins)))=>Some(equation(v 0)(k P.Copy[c(Save2 b)[v 1;v 2;v 3;v 4;v 5;v 6;v 7]]))
 |C(Save2 false),K(B.K(N.K(S.K P.Twins)))=>Some(equation(v 5)(k P.Copy[c Found[v 0;v 1;v 4;v 6;v 7;c(Restore false)[v 3;v 2;v 8]]]))
 |C(Save2 true),K(B.K(N.K(S.K P.Twins)))=>Some(equation(v 6)(c Pull[v 5;v 0;v 1;v 4;v 7;c(Restore true)[v 3;v 2;v 8]]))
 |C Pull,K(B.K(N.K(S.C S.Cons)))=>Some(equation(v 0)(k P.Drop[c DropCursor[v 1;v 2;v 3;v 4;v 5;v 6;v 7]]))
 |C DropCursor,K(B.K(N.K(S.K P.Done)))=>Some(equation(v 1)(k P.Drop[c Right[v 0;v 2;v 3;v 4;v 5;v 6]]))
 |C Right,K(B.K(N.K(S.K P.Done)))=>Some(equation(v 0)(c PopRight[v 1;v 2;v 3;v 4;v 5]))
 |C PopRight,K(B.K(N.K(S.C S.Cons)))=>Some(equation(v 0)(k P.Copy[c Found[v 2;v 3;v 4;v 1;v 5;v 6]]))
 |C Found,K(B.K(N.K(S.K P.Twins)))=>Some(walk(v 4)(v 2)(sc S.Cons[v 0;v 5])(c Range[v 3;v 1;v 6])(v 7))
 |C(Restore b),C Done=>Some(done_(sc(S.Cell b)[v 4;v 5;v 0])(v 1)(v 2)(v 3)(v 6))
 |C Index,C Done=>Some(equation(v 0)(sc S.Scan[k P.Empty[];sc S.Nil[];sc S.Nil[];c Hold[v 1;v 2;v 3;v 4]]))
 |C Hold,K(B.K(N.K(S.C S.Bank)))=>Some(equation(c Located[v 0;v 1;v 2;v 3;v 4;v 5])(v 6))
 |_,_=>None end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(B.table p n). Proof. reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?6)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[[[[p|p]|p]|p]|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 6.
Proof. intros[p|p][n|n]g E.
 - rewrite inherited in E;destruct(B.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   eapply embedded;[exact(fun _=>eq_refl)|exact(fun _=>eq_refl)|apply B.signature|exact R].
 - pose proof(local(K p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L M] V] D] A] Z];repeat split;auto using conservation,internal_ok.
 - discriminate.
 - pose proof(local(C p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L M] V] D] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition word {A:Set} bs:=rename K(@B.word A bs).
Definition words {A:Set} xs:=rename K(@B.words A xs).
Definition tape {A:Set} xs:=rename K(@B.tape A xs).
Definition span:=(list bool*list bool)%type.
Fixpoint ranges {A:Set}(xs:list span):term label A:=match xs with []=>sc S.Nil[]|(a,b)::tl=>c Range[word a;word b;ranges tl]end.
Definition frame {A:Set} r(o:term label A):=c(Restore(S.fork r))[word(S.op r);word(S.site r);o].
Fixpoint pending {A:Set} rs(o:term label A):=match rs with []=>o|r::tl=>pending tl(frame r o)end.
Lemma pending_app {A:Set} xs:forall ys(o:term label A),pending(xs++ys)o=pending ys(pending xs o).
Proof. induction xs;cbn;auto. Qed.
Lemma ground {A B0:Set} bs(f:A->term label B0):sub_term f(rename K(@B.word A bs))=word bs.
Proof. induction bs;[reflexivity|change(k(P.Bit a)[sub_term f(rename K(B.word bs))]=k(P.Bit a)[word bs]);now rewrite IHbs]. Qed.
Lemma copy {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(k P.Copy[o]))(1+2*length bs)(1+2*length bs)(equation(k P.Twins[word bs;word bs])o).
Proof. pose proof(@B.copy unit bs(var tt))as P0;pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)B.pos pos B.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as R.
 cbn[graft place B.k rename sub_graph sub_term map]in R;now rewrite !ground in R. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Ltac copy1:=eapply W.link;[apply copy|].
Definition state {A:Set} rs cur stk acc(o:term label A):=walk(tape rs)(word cur)(words stk)(ranges acc)o.
Definition output {A:Set} rs cur stk acc(o:term label A):=done_(tape rs)(word cur)(words stk)(ranges acc)o.
Lemma drop {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(k P.Drop[o]))(S(length bs))(S(length bs))(equation(k P.Done[])o).
Proof. revert o;induction bs as[|[|]bs IH];intro o;[fire| |];eapply W.step with(v:=1)(n:=S(length bs))(w:=S(length bs));[apply W.firing;reflexivity|apply IH|apply W.firing;reflexivity|apply IH]. Qed.
Lemma atom {A:Set} op p xs last stk acc(o:term label A):let r:=S.Token false op p in exists d,W.path pos table
 (state(r::xs)last stk acc o)d d(state xs p(last::stk)((p,last)::acc)(frame r o)) /\ d<=4*length p+2*length last+7.
Proof. intro r;eexists;split;[step1;copy1;step1;copy1;step1;copy1;fire|unfold r;cbn [S.site];lia]. Qed.
Lemma binary {A:Set} op p xs cur l last stk acc(o:term label A):let r:=S.Token true op p in exists d,W.path pos table
 (state(r::xs)cur(l::last::stk)acc o)d d(state xs p(last::stk)((p,last)::acc)(frame r o)) /\
 d<=4*length p+length cur+length l+2*length last+13.
Proof. intro r;eexists;split.
 - step1;copy1;step1;copy1;step1;step1;eapply W.link;[apply drop|];step1;eapply W.link;[apply drop|];step1;step1;copy1;fire.
 - unfold r;cbn [S.site];lia.
Qed.
Lemma rebuild {A:Set} rs:forall xs cur stk acc(o:term label A),W.path pos table(output xs cur stk acc(pending rs o))
 (length rs)(length rs)(output(rs++xs)cur stk acc o).
Proof. induction rs as[|[b op p]rs IH];intros;[constructor|];replace(length(S.Token b op p::rs))with(length rs+1)by(cbn;lia).
 cbn[pending];eapply W.link;[apply IH|fire]. Qed.
Print Assumptions atom.
Print Assumptions binary.
Print Assumptions rebuild.
Print Assumptions signature.
