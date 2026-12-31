From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope RAMDeclarations RAMScopeLanes RAMAncestors FileBindings PhysicalHeads.
From PTSrk.ExplicitPTS.research Require RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Bank:=RadixRAMSourceBank. Module V:=RadixRAMSource. Module D:=RadixRAMStatements. Module Q:=RadixRAMScopeRun. Module Evt:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings.
Inductive kind:Set:=Sort|Index|Other.
Definition encoded k:=match k with Sort=>R.zero|Index=>R.Small true false false false false false false|Other=>R.Small false true false false false false false end.
Definition tagged k a:I.entry:=(encoded k,a,[]).
Definition abstract k a:=match k with Sort=>universe(number a)|Index=>if number a=?0 then zero_index else other|Other=>other end.
Definition instruction t:=match t with rSort _|eSort _=>Some Sort|rVar _|eVar _=>Some Index|eCast=>None|_=>Some Other end.
Definition step (x:I.entry)(prev:kind*list bool):=let '(s,a,_):=x in match instruction(S.F.tag_of s)with Some k=>(k,a)|None=>prev end.
Fixpoint next xs:kind*list bool:=match xs with []=>(Other,[])|x::ys=>step x(next ys)end.
Definition at_pos xs i:=next(skipn i xs).
Definition head_at xs i:=let '(k,a):=at_pos xs i in abstract k a.
Lemma skip_at {A} (xs:list A):forall i r,nth_error xs i=Some r->skipn i xs=r::skipn(S i)xs.
Proof. induction xs as[|a xs IH];intros[|i]r E0;cbn[nth_error skipn]in *;try discriminate;[now injection E0 as <-|now apply IH]. Qed.
Lemma row_next rs i x:nth_error rs i=Some x->at_pos rs i=step x(at_pos rs(S i)).
Proof. intros E0;unfold at_pos;rewrite(@skip_at _ _ _ _ E0);reflexivity. Qed.
Lemma tags s a:instruction(S.F.tag_of s)=instruction(S.scope_tag(s,a)).
Proof. unfold S.scope_tag;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);reflexivity. Qed.
Lemma raw_semantics w rs p t:Forall(I.uniform w)rs->placed(map I.decoded rs)p(raw_node t)->head_at rs p=head_of t.
Proof. intros U X;destruct(@RadixRAMPaths.row_head w rs p(raw_node t) U X)as(s&a&e&At&Tag&W&_).
 unfold head_at;rewrite(row_next rs p At);cbn[step];rewrite(tags s a),Tag;destruct t as[r|j|k|op l b];try destruct op;cbn[raw_node top instruction abstract head_of].
 all:unfold S.scope_tag in Tag;cbn[fst snd]in Tag;destruct(S.F.tag_of s);cbn[load_arg top raw_node]in Tag;try destruct(number a=?0)eqn:Z;try discriminate;try congruence;
 injection Tag as <-;destruct(number a);cbn in *;congruence. Qed.
Lemma proof_semantics w rs g c:Forall(I.uniform w)rs->forall p h,placed(map I.decoded rs)p(proof_node c)->scoped_code g h c=true->head_at rs p=head_of(RecordRequests.erase c).
Proof.
 intros U;induction c;intros p h X Scope.
 all:destruct(@RadixRAMPaths.row_head w rs p _ U X)as(s&a&e&At&Tag&W&_).
 all:unfold head_at;rewrite(row_next rs p At);cbn[step];rewrite(tags s a),Tag;try destruct name;cbn[proof_node top instruction abstract head_of scoped_code scoped_name RecordRequests.erase]in *;try discriminate;try reflexivity.
 all:try solve[unfold S.scope_tag in Tag;cbn[fst snd]in Tag;destruct(S.F.tag_of s);cbn[load_arg]in Tag;try destruct(number a=?0)eqn:Z;try discriminate;try congruence;injection Tag as <-;destruct(number a);cbn in *;congruence].
 repeat rewrite andb_true_iff in Scope;apply(IHc1 (S p)h);[exact(@located_child _ _ _ 0 _ X eq_refl)|tauto]. Qed.
Definition meaning rs i:=let '(k,a):=at_pos rs i in tagged k a.
Record represents w(rs:list I.entry) from t:Prop:=Memory{shaped:fits w t;bounded:forall k,length k=w->entry_fee(read k t)<=w;
 present:forall k,length k=w->from<=number k<length rs->read k t=Some(meaning rs(number k))}.
Lemma blank w rs:represents w rs(length rs)Empty.
Proof. constructor;[constructor|intros;rewrite empty_read;cbn;lia|intros;lia]. Qed.
Lemma update w rs p t k a:represents w rs(S(number p))t->length p=w->length a<=w->at_pos rs(number p)=(k,a)->
 represents w rs(number p)(write p(tagged k a)t).
Proof. intros M W A0 Val;constructor.
 - rewrite <-W;apply update_shape;now rewrite W;apply(shaped M).
 - intros j J;rewrite read_write by(rewrite W;first[exact(shaped M)|congruence]);destruct(list_eq_dec Bool.bool_dec p j);[cbn[tagged entry_fee length];lia|apply bounded with(rs:=rs)(from:=S(number p));assumption].
 - intros j J Range;rewrite read_write by(rewrite W;first[exact(shaped M)|congruence]);destruct(list_eq_dec Bool.bool_dec p j)as[<-|Ne];[unfold meaning;now rewrite Val|apply(present M j J);destruct(Nat.eq_dec(number j)(number p));[exfalso;apply Ne,digits_unique;congruence|lia]]. Qed.
Inductive control:Set:=Pred|Back|Stop|More|Advance(k:kind)|Save(k:kind)|Lookup(k:kind)|Pick(k:kind)|Discard|Ready(k:kind)|Continue(k:kind)|Key(k:kind)|After(k:kind)|Built(k:kind).
Inductive label:Set:=Old(s:Bank.label)|New(c:control).
Definition bnd s:=Old(Bank.bnd s).
Definition gate x:=bnd(Bnd.gate x).
Definition hop c:=Old(Bank.Old(V.hop c)).
Definition row c:=Old(Bank.row c).
Definition hd h:=Old(Bank.Old(V.Old(D.Old(Q.src(RadixRAMBuild.hd h))))).
Definition word {A:Set} x:=rename Old(@Bank.word A x).
Definition store {A:Set} t:=rename Old(@Bank.store A t).
Definition val {A:Set} x:=rename bnd(@Bnd.val A x).
Definition pos k:=match k with Old s=>Bank.pos s|New Stop|New More|New(Built _)=>true|_=>false end.
Definition aux k:=match k with Old s=>Bank.aux s|New Stop=>0|New Pred|New Back|New More=>1|New Discard=>2|New(Built _)=>3
 |New(Advance _)|New(After _)|New(Save _)|New(Continue _)|New(Lookup _)=>4|New(Ready _)|New(Pick _)|New(Key _)=>5 end.
Definition check {A:Set} n(o:term label A):=equation n(node(New Pred)[o]).
Definition loop {A:Set} k m db n a(o:term label A):=check n(node(New(Advance k))[m;db;a;o]).
Definition stop {A:Set} (o:term label A):=equation(node(New Stop)[])o.
Definition more {A:Set} n(o:term label A):=equation(node(New More)[n])o.
Definition before {A:Set} s x y:=@equation label A s(node(hop RadixRAMChild.Discard)[node(New Discard)[x;y]]).
Definition built {A:Set} k m db a(o:term label A):=equation(node(New(Built k))[m;db;a])o.
Definition keep {A:Set} k db p a(o:term label A):=equation db(node(gate RadixRAMTrie.Put)[p;node(gate(RadixRAMTrie.Value(encoded k)))[a;word[]];node(bnd(Bnd.New Bnd.Saved))[o]]).
Definition scrub {A:Set} op prev a e m db p old(o:term label A):=match op with Some k=>before e old(node(hop RadixRAMChild.Discard)[node(New(Ready k))[m;db;p;a;o]])
 |None=>before e a(node(hop RadixRAMChild.Discard)[node(New(Ready prev))[m;db;p;old;o]]) end.
Definition fresh_rules posi neg:option(graph label nat):=let v:=@var label nat in match neg,posi with
 |Pred,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data E))))))))))))))))))))))))))))))))=>Some(stop(v 0))
 |Pred,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data(Digit true)))))))))))))))))))))))))))))))))=>Some(more(node(hd(Digit false))[v 0])(v 1))
 |Pred,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data(Digit false)))))))))))))))))))))))))))))))))=>Some(check(v 0)(node(New Back)[v 1]))
 |Back,New Stop=>Some(stop(v 0))
 |Back,New More=>Some(more(node(hd(Digit true))[v 0])(v 1))
 |Advance k,New Stop=>Some(built k(v 0)(v 1)(v 2)(v 3))
 |Advance k,New More=>Some(equation(v 0)(node(row Rows.Copy)[node(New(Save k))[v 1;v 2;v 3;v 4]]))
 |Save k,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))))))))=>Some(equation(v 2)(node(gate RadixRAMTrie.Read)[v 0;node(New(Lookup k))[v 3;v 1;v 4;v 5]]))
 |Lookup k,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))))))))))))))))))))))=>Some(equation(v 1)(node(New(Pick k))[v 0;v 2;v 3;v 4;v 5]))
 |Pick k,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))))))))))))))))))))))=>Some(scrub(instruction(S.F.tag_of s))k(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6))
 |Discard,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))))))))=>Some(equation(v 0)(v 1))
 |Ready k,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))))))))=>Some(equation(v 3)(node(row Rows.Copy)[node(New(Continue k))[v 0;v 1;v 2;v 4]]))
 |Continue k,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))))))))=>Some(equation(v 4)(node(row Rows.Copy)[node(New(Key k))[v 0;v 1;v 2;v 3;v 5]]))
 |Key k,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))))))))=>Some(keep k(v 5)(v 0)(v 2)(node(New(After k))[v 4;v 1;v 3;v 6]))
 |After k,Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.New Bnd.Installed)))))))=>Some(loop k(v 1)(v 0)(v 2)(v 3)(v 4))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(Bank.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(Bank.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:Bank.label|-_=>destruct x|x:V.label|-_=>destruct x|x:D.label|-_=>destruct x|x:Q.label|-_=>destruct x|x:Evt.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:Bank.control|-_=>destruct x|x:V.control|-_=>destruct x|x:D.control|-_=>destruct x|x:Q.control|-_=>destruct x|x:Evt.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMBranch.control|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:kind|-_=>destruct k|x:R.symbol|-_=>destruct x|k:Datatypes.comparison|-_=>destruct k|x:V.template|-_=>destruct x|x:ClosedTarget.op|-_=>destruct x end;try reflexivity;unfold tested;cbn[fresh_rules];match goal with x:R.small|-_=>destruct(instruction(S.F.tag_of x))end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(Bank.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old Bank.pos pos Bank.aux aux Bank.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)Bank.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(Bnd.table x y).
Proof. unfold bnd;rewrite inherited,Bank.bnd_rules;destruct(Bnd.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Local Ltac word_proof k:=unfold word,Bank.word,V.word,D.word,Q.word,Bnd.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma bnd_word {A D0:Set} k(f:A->term label D0):sub_term f(rename bnd(@Bnd.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_lift {A:Set} k:rename bnd(@Bnd.word A k)=word k. Proof. word_proof k. Qed.
Lemma bnd_val {A D0:Set} x(f:A->term label D0):sub_term f(rename bnd(@Bnd.val A x))=val x.
Proof. unfold val;destruct x as[[[s a]e]|];[change(sub_term f(rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]))=rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]));cbn[rename sub_term map];now rewrite !bnd_word,!bnd_lift|reflexivity]. Qed.
Lemma lift_store {A:Set} t:rename bnd(@Bnd.store A t)=store t. Proof. unfold store,Bank.store,V.store,D.store,Q.store;rewrite !rename_twice;reflexivity. Qed.
Lemma bnd_store {A D0:Set} t(f:A->term label D0):sub_term f(rename bnd(@Bnd.store A t))=store t.
Proof. rewrite <-lift_store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Tip)[Bnd.val(Some(s,a,e))]))=node(gate RadixRAMTrie.Tip)[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite bnd_val.
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Pair)[Bnd.store l;Bnd.store r]))=node(gate RadixRAMTrie.Pair)[rename bnd(Bnd.store l);rename bnd(Bnd.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.
Definition val_view {A:Set} s a e:@val A(Some(s,a,e))=node(gate(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val;change(@rename _ _ bnd A(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e])=node(gate(RadixRAMTrie.Value s))[word a;word e]);cbn[rename map];now rewrite !bnd_lift. Qed.
Local Ltac from_bind o P0:=let G:=fresh in pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[Bnd.fetch Bnd.put Bnd.installed graft place rename sub_graph sub_term map]in G;rewrite ?bnd_word,?bnd_store,?bnd_val in G;exact G.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@Bnd.copy unit k(var tt))as P0;from_bind o P0. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(hop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(hop RadixRAMChild.Gone)[])o).
Proof. pose proof(@Bnd.erase unit k(var tt))as P0;from_bind o P0. Qed.
Lemma discard {A:Set} bs x(y:term label A):W.path pos table(before(word bs)x y)(2+length bs)(2+length bs)(equation x y).
Proof. replace(2+length bs)with((1+length bs)+1)by lia;eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]. Qed.
Lemma fetch {A:Set} w rs t p(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->
 exists n,W.path pos table(equation(store t)(node(gate RadixRAMTrie.Read)[word p;o]))n n(equation(node(gate RadixRAMTrie.Reply)[store t;val(nth_error rs(number p))])o)/\n<=7*w+8.
Proof. intros M U P0;destruct(@Bnd.read unit p t(var tt)ltac:(rewrite P0;exact(proj1 M)))as[n[Trace C]];rewrite (proj2 M p P0)in Trace,C.
 exists n;split;[from_bind o Trace|];destruct(nth_error rs(number p))as[[[s a]e]|]eqn:N;cbn[entry_fee]in C;[apply nth_error_In in N;rewrite Forall_forall in U;destruct(U _ N);cbn in *;lia|lia]. Qed.
Lemma save {A:Set} w rs from db p k a(o:term label A):represents w rs from db->length p=w->
 exists n,W.path pos table(keep k(store db)(word p)(word a)o)n n(equation(node(bnd(Bnd.New Bnd.Installed))[store(write p(tagged k a)db)])o)/\n<=4*w+8.
Proof. intros M P0;destruct(@Bnd.install unit p db(encoded k)a[](var tt)ltac:(rewrite P0;exact(shaped M)))as[n[Trace C]];exists n;split;[from_bind o Trace|pose proof(bounded M p P0);lia]. Qed.
Definition pred_answer {A:Set}(n:list bool)(o:term label A):=if number n=?0 then stop o else more(word(Bits.decrement n))o.
Lemma predecessor {A:Set} n:forall(o:term label A),exists d,W.path pos table(check(word n)o)d d(pred_answer n o)/\d<=2*length n+1.
Proof. induction n as[|[|]n IH];intro o.
 - exists 1;split;[apply W.one,W.firing;reflexivity|cbn;lia].
 - exists 1;split;[unfold pred_answer;cbn[number Nat.b2n Nat.eqb];apply W.one,W.firing;reflexivity|cbn;lia].
 - destruct(IH(node(New Back)[o]))as[d[Trace C]];exists(1+(d+1));split;[|cbn[length];lia];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Trace|].
   unfold pred_answer;cbn[number Nat.b2n Bits.decrement];destruct(Nat.eqb_spec(number n)0)as[Yes|No];[rewrite Yes;cbn;apply W.one,W.firing;reflexivity|].
   match goal with |-context[?i =? 0]=>rewrite(proj2(Nat.eqb_neq i 0)ltac:(lia))end;apply W.one,W.firing;reflexivity. Qed.
Definition subcase {A:Set} prev n a e m db p old(o:term label A):=equation(node(gate(RadixRAMTrie.Value n))[word a;word e])(node(New(Pick prev))[m;db;p;word old;o]).
Definition chosen {A:Set} k m db p a(o:term label A):=equation(word a)(node(row Rows.Copy)[node(New(Continue k))[m;db;p;o]]).
Lemma scrub_fire {A:Set} prev s a e m db p old(o:term label A):W.path pos table(subcase prev s a e m db p old o)1 1(scrub(instruction(S.F.tag_of s))prev(word a)(word e)m db p(word old)o).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(gate(RadixRAMTrie.Value s))[word a;word e])[word a;word e;m;db;p;word old;o])
 (scrub(instruction(S.F.tag_of s))prev(var 0)(var 1)(var 2)(var 3)(var 4)(var 5)(var 6)))=Some(scrub(instruction(S.F.tag_of s))prev(word a)(word e)m db p(word old)o)).
 destruct(instruction(S.F.tag_of s));reflexivity. Qed.
Lemma scrub_path {A:Set} prev s a e m db p old(o:term label A):let '(k,bs):=step(s,a,e)(prev,old)in exists n,W.path pos table(subcase prev s a e m db p old o)n n(chosen k m db p bs o)/\n<=length e+length old+length a+5.
Proof.
 destruct(instruction(S.F.tag_of s))as[k|]eqn:K;cbn[step];rewrite K.
 - exists(1+((2+length e)+((1+length old)+1)));split;[|lia];eapply W.link with(h:=scrub(Some k)prev(word a)(word e)m db p(word old)o);[rewrite <-K;apply scrub_fire|].
   eapply W.link;[apply discard|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
 - exists(1+((2+length e)+((1+length a)+1)));split;[|lia];eapply W.link with(h:=scrub None prev(word a)(word e)m db p(word old)o);[rewrite <-K;apply scrub_fire|].
   eapply W.link;[apply discard|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]. Qed.
Definition read_prev {A:Set} k m db p a(o:term label A):=equation(node(New More)[word p])(node(New(Advance k))[m;db;word a;o]).
Lemma head_step {A:Set} w rs t db p k a old(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->length a<=w->represents w rs(S(number p))db->
 nth_error rs(number p)=Some old->let '(k',a'):=step old(k,a)in exists n,W.path pos table(read_prev k(store t)(store db)p a o)n n
 (loop k'(store t)(store(write p(tagged k' a')db))(word p)(word a')o)/\length a'<=w/\n<=24*w+35.
Proof.
 intros M U Wp Wa Db At;destruct old as[[s b]e];assert(PE:I.uniform w(s,b,e))by(rewrite Forall_forall in U;apply U;eapply nth_error_In;exact At);destruct PE as[Wb We];cbn[fst snd]in Wb,We.
 destruct(@fetch A w rs t p(node(New(Lookup k))[store db;word p;word a;o])M U Wp)as[i[Get Ic]];rewrite At,val_view in Get.
 pose proof(@scrub_path A k s b e(store t)(store db)(word p)a o)as SC;set(z:=step(s,b,e)(k,a)).
 assert(Wv:length(snd z)<=w)by(unfold z;cbn[step];destruct(instruction(S.F.tag_of s));cbn[snd];lia).
 unfold z in Wv;destruct(step(s,b,e)(k,a))as[k' val0]eqn:Z;cbn[snd]in Wv;destruct SC as[j[J Jc]].
 destruct(@save A w rs _ db p k' val0(node(New(After k'))[store t;word p;word val0;o])Db Wp)as[f[Saved Fc]].
 exists(1+((1+2*length p)+(1+(i+(1+(j+((1+2*length val0)+(1+((1+2*length p)+(1+(f+1)))))))))));split;[|split;[exact Wv|lia]].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Get|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact J|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|].
 eapply W.link with(h:=keep k'(store db)(word p)(word val0)(node(New(After k'))[store t;word p;word val0;o]));[apply W.one,W.firing;destruct k';reflexivity|];eapply W.link;[exact Saved|apply W.one,W.firing;reflexivity]. Qed.
Theorem sweep {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->forall n p db k a(o:term label A),length p=w->number p=n->n<=length rs->
 represents w rs n db->length a<=w->at_pos rs n=(k,a)->exists final tag bits d,W.path pos table(loop k(store t)(store db)(word p)(word a)o)d d(built tag(store t)(store final)(word bits)o)/\
 represents w rs 0 final/\length bits<=w/\at_pos rs 0=(tag,bits)/\d<=(n+1)*(26*w+38).
Proof.
 intros M U n;induction n as[|n IH];intros p db k a o P0 N Lim Db Wa Val.
 - destruct(@predecessor A p(node(New(Advance k))[store t;store db;word a;o]))as[i[Pre Cost]];unfold pred_answer in Pre;rewrite N in Pre;cbn[Nat.eqb]in Pre;
 exists db,k,a,(i+1);split;[eapply W.link;[exact Pre|apply W.one,W.firing;reflexivity]|split;[exact Db|split;[exact Wa|split;[exact Val|lia]]]].
 - set(p':=Bits.decrement p);assert(W0:length p'=w)by(unfold p';now rewrite Bits.dec_length);assert(N0:number p'=n)by(unfold p';rewrite Bits.dec_value,N by lia;reflexivity).
   destruct(nth_error rs n)as[old|]eqn:E0;[|apply nth_error_None in E0;lia]. pose proof(@row_next rs n old E0)as Next;rewrite Val in Next.
   destruct(@predecessor A p(node(New(Advance k))[store t;store db;word a;o]))as[i[Pre Cost]];unfold pred_answer in Pre;rewrite N in Pre;cbn[Nat.eqb]in Pre;fold p' in Pre.
   pose proof(@head_step A w rs t db p' k a old o M U W0 Wa ltac:(now rewrite N0)ltac:(now rewrite N0))as Go;destruct(step old(k,a))as[k' a']eqn:T0;destruct Go as[j[Step[Wa' Jc]]].
   set(db':=write p'(tagged k' a')db);assert(Shape:represents w rs n db')by(rewrite <-N0;apply update;[now rewrite N0|exact W0|exact Wa'|now rewrite N0]).
   destruct(IH p' db' k' a' o W0 N0 ltac:(lia)Shape Wa' Next)as(final&tag&bits&f&Rest&Sound&Width&Root&Fc).
   exists final,tag,bits,(i+(j+f));split;[eapply W.link;[exact Pre|];eapply W.link;[exact Step|exact Rest]|split;[exact Sound|split;[exact Width|split;[exact Root|lia]]]]. Qed.
Definition run {A:Set} m extent(o:term label A):=loop Other m(store Empty)extent(word[])o.
Theorem heads {A:Set} w rs t extent(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length extent=w->number extent=length rs->
 exists final k a n,W.path pos table(run(store t)(word extent)o)n n(built k(store t)(store final)(word a)o)/\represents w rs 0 final/\
 at_pos rs 0=(k,a)/\length a<=w/\n<=(length rs+1)*(26*w+38).
Proof. intros M U W L0;assert(Last:at_pos rs(length rs)=(Other,[]))by(unfold at_pos;rewrite skipn_all;reflexivity).
 destruct(@sweep A w rs t M U(length rs)extent Empty Other []o W L0 ltac:(lia)(blank w rs)ltac:(cbn;lia)Last)as(final&k&a&n&Trace&Db&Wa&E0&Cost).
 exists final,k,a,n;split;[exact Trace|auto]. Qed.
Definition kinds:=[Sort;Index;Other].
Definition controls:=[Pred;Back;Stop;More;Discard]++flat_map(fun k=>[Advance k;Save k;Lookup k;Pick k;Ready k;Continue k;Key k;After k;Built k])kinds.
Definition labels:=map Old Bank.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,Bank.finite_signature|right;apply in_map];destruct c;try destruct k;cbn;tauto. Qed.
Print Assumptions heads.
Print Assumptions raw_semantics.
Print Assumptions proof_semantics.
Print Assumptions signature.
Print Assumptions finite_signature.
