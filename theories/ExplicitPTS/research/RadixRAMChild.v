From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests.
From PTSrk.ExplicitPTS.research Require RadixRAMBuild RadixRAMTrie RadixBackendStream RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive action:Set:=Successor|ExclusiveEnd.
Inductive control:Set:=State|Do(op:action)|Incremented|Copied|Borrowed|Take|Discard|Gone|EraseArg|ReturnEnd|Clear|ToZero|ZeroWord|ReturnZero.
Inductive label:Set:=Old(s:RadixRAMBuild.label)|New(c:control).
Definition hd h:=Old(RadixRAMBuild.hd h).
Definition tr s:=Old(RadixRAMBuild.tr s).
Definition row s:=Old(RadixRAMBuild.rowop s).
Definition num s:=Old(RadixRAMBuild.bits s).
Definition pos k:=match k with Old s=>RadixRAMBuild.pos s|New State|New Gone|New ZeroWord=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMBuild.aux s|New Gone=>0|New(Do _)|New Discard|New Clear|New ToZero|New ZeroWord=>1
 |New EraseArg=>4|New ReturnEnd|New Take=>3|_=>2 end.
Definition word {A:Set} k:=rename Old(@RadixRAMBuild.word A k).
Definition store {A:Set} t:=rename Old(@RadixRAMBuild.store A t).
Definition val {A:Set} r:=rename Old(@RadixRAMBuild.value A r).
Definition state {A:Set} t k(o:term label A):=equation(node(New State)[t;k])o.
Definition new_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |Do Successor,New State=>Some(equation(v 1)(node(num Bits.Inc)[node(New Incremented)[v 0;v 2]]))
 |Do ExclusiveEnd,New State=>Some(equation(v 1)(node(row Rows.Copy)[node(New Copied)[v 0;v 2]]))
 |Incremented,Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))=>
     Some(state(v 1)(v 0)(v 2))
 |Copied,Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))=>
     Some(equation(v 2)(node(tr RadixRAMTrie.Read)[v 0;node(New Borrowed)[v 1;v 3]]))
 |Borrowed,Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply))=>
     Some(equation(v 1)(node(New Take)[v 0;v 2;v 3]))
 |Take,Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.None_))=>Some(equation(v 1)(node(New Clear)[node(New ReturnZero)[v 0;v 2]]))
 |Take,Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value _)))=>
     Some(equation(v 3)(node(New Discard)[node(New EraseArg)[v 0;v 2;v 1;v 4]]))
 |Discard,Old(RadixRAMBuild.Old(RadixRAMTrie.Old s))=>match RadixBackendStream.head_at s with
    Some E=>Some(equation(node(New Gone)[])(v 0))|Some(Digit _)=>Some(equation(v 0)(node(New Discard)[v 1]))|_=>None end
 |EraseArg,New Gone=>Some(equation(v 0)(node(New Discard)[node(New ReturnEnd)[v 1;v 2;v 3]]))
 |ReturnEnd,New Gone=>Some(state(v 0)(v 1)(v 2))
 |Clear,Old(RadixRAMBuild.Old(RadixRAMTrie.Old s))=>match RadixBackendStream.head_at s with
    Some E=>Some(equation(node(New ZeroWord)[node(hd E)[]])(v 0))|Some(Digit _)=>Some(equation(v 0)(node(New Clear)[node(New ToZero)[v 1]]))|_=>None end
 |ToZero,New ZeroWord=>Some(equation(node(New ZeroWord)[node(hd(Digit false))[v 0]])(v 1))
 |ReturnZero,New ZeroWord=>Some(state(v 1)(v 0)(v 2))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMBuild.table q s)|_=>None end|New c=>new_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMBuild.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match new_rules p c with None=>true|Some g=>
 pos p && negb(pos(New c)) && conserved(free_names g)(seq 0(aux p+aux(New c))) &&bound_ok g && graph_arity aux g &&(size g<=?8)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x
 |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:R.symbol|-_=>destruct x|x:head|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:Bits.op|-_=>destruct x|x:control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:action|-_=>destruct x end;try reflexivity.
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMBuild.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   apply(embedded Old RadixRAMBuild.pos pos RadixRAMBuild.aux aux RadixRAMBuild.table 12 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMBuild.signature R0).
 - change(new_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMBuild.word A k))=word k.
Proof. unfold word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma sub_val {A D:Set} r(f:A->term label D):sub_term f(rename Old(@RadixRAMBuild.value A r))=val r.
Proof. unfold val;destruct r as[[[s a]e]|];[rewrite !RadixRAMBuild.val_view;cbn[rename sub_term map];rewrite !sub_word|];reflexivity. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@RadixRAMBuild.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(RadixRAMBuild.tr RadixRAMTrie.Tip)[RadixRAMBuild.value(Some(s,a,e))]))=
    rename Old(node(RadixRAMBuild.tr RadixRAMTrie.Tip)[RadixRAMBuild.value(Some(s,a,e))]));cbn[rename sub_term map];rewrite sub_val;reflexivity.
 - change(sub_term f(rename Old(node(RadixRAMBuild.tr RadixRAMTrie.Pair)[RadixRAMBuild.store l;RadixRAMBuild.store r]))=
    rename Old(node(RadixRAMBuild.tr RadixRAMTrie.Pair)[RadixRAMBuild.store l;RadixRAMBuild.store r]));cbn[rename sub_term map];now rewrite L,R'.
Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)
 (equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMBuild.copy_word unit k(var tt))as P;
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma next {A:Set} k(o:term label A):exists d,W.path pos table(equation(word k)(node(num Bits.Inc)[o]))d d(equation(node(num(Bits.Return true))[word(increment k)])o)/\d<=2*length k+1.
Proof. destruct(@RadixRAMBuild.inc unit k(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma read_at {A:Set} w k t rs(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(store t)(node(tr RadixRAMTrie.Read)[word k;o]))d d
 (equation(node(tr RadixRAMTrie.Reply)[store t;val(nth_error rs(number k))])o)/\d<=7*w+8.
Proof. intros M U L;destruct(@RadixRAMBuild.lookup unit w k t rs(var tt) M U L)as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word,!sub_store,sub_val in Run. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(New Discard)[o]))(1+length bs)(1+length bs)
 (equation(node(New Gone)[])o).
Proof. induction bs as[|b bs IH];[apply W.one,W.firing;reflexivity|];replace(1+length(b::bs))with(1+(1+length bs))by(cbn[length];lia);
 eapply W.link;[apply W.one,W.firing;reflexivity|apply IH]. Qed.
Lemma clear_word {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(New Clear)[o]))(1+2*length bs)(1+2*length bs)
 (equation(node(New ZeroWord)[word(repeat false(length bs))])o).
Proof. revert o;induction bs as[|b bs IH];intro o;[apply W.one,W.firing;reflexivity|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn[length];lia).
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply(IH(node(New ToZero)[o]))|apply W.one,W.firing;reflexivity]. Qed.
Lemma inc_path {A:Set} t k(o:term label A):exists d,W.path pos table(state t(word k)(node(New(Do Successor))[o]))d d(state t(word(increment k))o)/\d<=2*length k+3.
Proof. destruct(@next A k(node(New Incremented)[t;o]))as[d[P C]];exists (1+(d+1));split;[|lia].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|apply W.one,W.firing;reflexivity]. Qed.
Definition end_word (rs:list I.entry) k:=match nth_error rs(number k) with Some((_,_),e)=>e|None=>repeat false(length k) end.
Lemma end_exact (rs:list I.entry) k:number(end_word rs k)=ends(map I.decoded rs)(number k).
Proof. unfold end_word,ends;rewrite nth_error_map;destruct(nth_error _ _)as[[[s a]e]|];[reflexivity|apply RadixRAMBuild.initial_zero]. Qed.
Lemma end_width w (rs:list I.entry) k:Forall(I.uniform w)rs->length k=w->length(end_word rs k)=w.
Proof. intros U L;unfold end_word;destruct(nth_error _ _)as[[[s a]e]|]eqn:Here;[apply nth_error_In in Here;apply(proj2(proj1(Forall_forall _ _) U _ Here))|now rewrite repeat_length]. Qed.
Theorem end_path {A:Set} w rs t k(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(state(store t)(word k)(node(New(Do ExclusiveEnd))[o]))d d(state(store t)(word(end_word rs k))o)/\d<=11*w+17.
Proof. intros M U L;destruct(@read_at A w k t rs(node(New Borrowed)[word k;o]) M U L)as[d[P C]].
 unfold end_word;destruct(nth_error rs(number k))as[[[s a]e]|]eqn:Hit.
 - assert(La:length a=w)by(apply nth_error_In in Hit;apply(proj1(proj1(Forall_forall _ _) U _ Hit))).
   exists(1+((1+2*length k)+(1+(d+(1+(1+((1+length k)+(1+((1+length a)+1)))))))));split;[|lia].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|].
   unfold val;rewrite RadixRAMBuild.val_view;cbn[rename map];fold(@word A a);fold(@word A e).
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|];
   eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
 - exists(1+((1+2*length k)+(1+(d+(1+(1+((1+2*length k)+1)))))));split;[|lia].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|].
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply clear_word|apply W.one,W.firing;reflexivity].
Qed.
Fixpoint jumps {A:Set} j(o:term label A):=match j with 0=>o|S i=>node(New(Do ExclusiveEnd))[jumps i o]end.
Definition at_child {A:Set} j(o:term label A):=node(New(Do Successor))[jumps j o].
Lemma iterate_ends {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->forall j k(o:term label A),length k=w->
 exists y d,W.path pos table(state(store t)(word k)(jumps j o)) d d(state(store t)(word y)o)/\length y=w/\number y=Nat.iter j(ends(map I.decoded rs))(number k)/\d<=j*(11*w+17).
Proof.
 intros M U j;induction j as[|j IH];intros k o L;[exists k,0;split;[constructor|auto]|].
 destruct(@end_path A w rs t k(jumps j o) M U L)as[a[P C]];destruct(IH (end_word rs k)o (@end_width w rs k U L))as[y[d[Q[E[N K]]]]].
 exists y,(a+d);split;[eapply W.link;eassumption|split;[exact E|split;[rewrite Nat.iter_succ_r,<-end_exact;exact N|cbn[Nat.mul];lia]]].
Qed.
Theorem child_address {A:Set} w rs t p k j(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->number k=p->S p<2^w->
 exists y d,W.path pos table(state(store t)(word k)(at_child j o)) d d(state(store t)(word y)o)/\
 length y=w/\number y=child(map I.decoded rs)p j/\d<= (2*w+3)+j*(11*w+17).
Proof.
 intros M U L V Bound;assert(L':length(increment k)=w)by(pose proof(RadixRAMBuild.inc_length k);assert(L2:length(increment k)<=w)by(apply S.F.increment_fits;lia);lia).
 destruct(@inc_path A (store t)k(jumps j o))as[a[Step C]];destruct(@iterate_ends A w rs t M U j(increment k)o L')as[y[d[P[E[N K]]]]].
 exists y,(a+d);split;[eapply W.link;eassumption|split;[exact E|split;[unfold child;now rewrite increment_value,V in N|lia]]].
Qed.
Definition controls:=[State;Do Successor;Do ExclusiveEnd;Incremented;Copied;Borrowed;Take;Discard;Gone;EraseArg;ReturnEnd;Clear;ToZero;ZeroWord;ReturnZero].
Definition labels:=map Old RadixRAMBuild.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMBuild.finite_signature|right;apply in_map];destruct c;try destruct op;cbn;tauto. Qed.
Print Assumptions child_address.
Print Assumptions end_path.
Print Assumptions finite_signature.
Print Assumptions signature.
