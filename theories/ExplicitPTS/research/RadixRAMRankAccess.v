From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads.
From PTSrk.ExplicitPTS.research Require RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Rw:=RadixRAMRankWords. Module H:=RadixRAMHeads. Module Bank:=RadixRAMSourceBank. Module V:=RadixRAMSource. Module D:=RadixRAMStatements. Module Q:=RadixRAMScopeRun. Module Evt:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings.
Lemma next_width w xs:Forall(I.uniform w)xs->forall k a,H.next xs=(k,a)->k<>H.Other->length a=w.
Proof. intro U;induction U as[|[[s b]e]xs Uniform Tail IH];intros k a E0 Ne;cbn[H.next H.step]in E0.
 - injection E0 as <- <-;congruence.
 - destruct(H.instruction(S.F.tag_of s))eqn:C;[injection E0 as <- <-;exact(proj1 Uniform)|];exact(IH k a E0 Ne). Qed.
Lemma row_width w rs p k a:Forall(I.uniform w)rs->H.at_pos rs p=(k,a)->k<>H.Other->length a=w.
Proof. intros U E0 Ne;eapply next_width;[rewrite Forall_forall;intros x K;rewrite Forall_forall in U;apply U;rewrite <-(firstn_skipn p rs);apply in_or_app;right;exact K|exact E0|exact Ne]. Qed.
Definition raw_rank rs p:=rank_of(H.head_at rs p).
Definition beta_rank rs p arg:=match H.head_at rs p with universe r=>Some r|zero_index=>raw_rank rs arg|other=>None end.
Definition field (s:R.small):=if R.a0 s then H.Index else if R.a1 s then H.Other else H.Sort.
Lemma field_code k:field(H.encoded k)=k. Proof. destruct k;reflexivity. Qed.
Inductive control:Set:=Take(beta:bool)|Row(beta:bool)|Inspect(beta:bool)(k:H.kind)|Zero|Box|Dispose|Result.
Inductive label:Set:=Old(s:Rw.label)|New(c:control).
Definition bnd s:=Old(Rw.bnd s).
Definition gate x:=bnd(Bnd.gate x).
Definition hop c:=Old(Rw.hop c).
Definition word {A:Set} x:=rename Old(@Rw.word A x).
Definition rank {A:Set}(r:option(list bool)):term label A:=match r with None=>node(Old(Rw.New Rw.Absent))[]|Some v=>node(Old(Rw.New Rw.Value))[word v]end.
Definition store {A:Set} t:=rename bnd(@Bnd.store A t).
Definition val {A:Set} x:=rename bnd(@Bnd.val A x).
Definition pos k:=match k with Old s=>Rw.pos s|New Result=>true|_=>false end.
Definition aux k:=match k with Old s=>Rw.aux s|New Box|New Result|New Dispose|New(Take _)=>2|New(Inspect _ _)=>4|_=>3 end.
Definition found {A:Set} m r(o:term label A):=equation(node(New Result)[m;r])o.
Definition open {A:Set} beta m p arg(o:term label A):=equation m(node(gate RadixRAMTrie.Read)[p;node(New(Take beta))[arg;o]]).
Definition discard {A:Set} d x y:=@equation label A d(node(hop RadixRAMChild.Discard)[node(New Dispose)[x;y]]).
Definition val_task {A:Set} beta k m x arg(o:term label A):=match k with H.Sort=>discard arg x(node(Old(Rw.New(Rw.Extend false)))[node(New Box)[m;o]])
 |H.Index=>if beta:bool then equation x(node(Old(Rw.Old(H.New H.Pred)))[node(New Zero)[m;arg;o]]) else discard x arg(node(hop RadixRAMChild.Discard)[node(New Dispose)[node(New Result)[m;rank None];o]])
 |H.Other=>discard x arg(node(hop RadixRAMChild.Discard)[node(New Dispose)[node(New Result)[m;rank None];o]])end.
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |Take b,Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Row b))[v 0;v 2;v 3]))
 |Row b,Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))))))))))))))))))))))))=>Some(equation(v 1)(node(hop RadixRAMChild.Discard)[node(New(Inspect b(field s)))[v 2;v 0;v 3;v 4]]))
 |Row _,Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.None_)))))))))))))))))))))))))=>Some(discard(v 1)(node(New Result)[v 0;rank None])(v 2))
 |Inspect b k,Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))))))))))=>Some(val_task b k(v 0)(v 1)(v 2)(v 3))
 |Zero,Old(Rw.Old(H.New H.Stop))=>Some(open false(v 0)(v 1)(word[])(v 2))
 |Zero,Old(Rw.Old(H.New H.More))=>Some(discard(v 0)(v 2)(node(hop RadixRAMChild.Discard)[node(New Dispose)[node(New Result)[v 1;rank None];v 3]]))
 |Box,Old(Rw.New Rw.Value)=>Some(found(v 1)(node(Old(Rw.New Rw.Value))[v 0])(v 2))
 |Dispose,Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))))))))))=>Some(equation(v 0)(v 1))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(Rw.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(Rw.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:Rw.label|-_=>destruct x|x:H.label|-_=>destruct x|x:Bank.label|-_=>destruct x|x:V.label|-_=>destruct x|x:D.label|-_=>destruct x|x:Q.label|-_=>destruct x|x:Evt.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:Rw.control|-_=>destruct x|x:H.control|-_=>destruct x|x:Bank.control|-_=>destruct x|x:V.control|-_=>destruct x|x:D.control|-_=>destruct x|x:Q.control|-_=>destruct x|x:Evt.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMBranch.control|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:H.kind|-_=>destruct k|x:R.symbol|-_=>destruct x|k:Datatypes.comparison|-_=>destruct k|x:V.template|-_=>destruct x|x:ClosedTarget.op|-_=>destruct x end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(Rw.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old Rw.pos pos Rw.aux aux Rw.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)Rw.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(Bnd.table x y).
Proof. unfold bnd;rewrite inherited,Rw.bnd_rules;destruct(Bnd.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Definition headlib s:=Old(Rw.Old s).
Lemma head_rules x y:table(headlib x)(headlib y)=option_map(place headlib)(H.table x y).
Proof. unfold headlib;rewrite inherited,Rw.inherited;destruct(H.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Local Ltac word_proof k:=unfold word,Rw.word,H.word,Bank.word,V.word,D.word,Q.word,Bnd.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma bnd_word {A D0:Set} k(f:A->term label D0):sub_term f(rename bnd(@Bnd.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_lift {A:Set} k:rename bnd(@Bnd.word A k)=word k. Proof. word_proof k. Qed.
Lemma rw_word {A D0:Set} k(f:A->term label D0):sub_term f(rename Old(@Rw.word A k))=word k. Proof. word_proof k. Qed.
Lemma hw_word {A D0:Set} k(f:A->term label D0):sub_term f(rename headlib(@H.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_val {A D0:Set} x(f:A->term label D0):sub_term f(rename bnd(@Bnd.val A x))=val x.
Proof. unfold val;destruct x as[[[s a]e]|];[change(sub_term f(rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]))=rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]));cbn[rename sub_term map];now rewrite !bnd_word,!bnd_lift|reflexivity]. Qed.
Lemma bnd_store {A D0:Set} t(f:A->term label D0):sub_term f(rename bnd(@Bnd.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Tip)[Bnd.val(Some(s,a,e))]))=node(gate RadixRAMTrie.Tip)[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite bnd_val.
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Pair)[Bnd.store l;Bnd.store r]))=node(gate RadixRAMTrie.Pair)[rename bnd(Bnd.store l);rename bnd(Bnd.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.
Definition val_view {A:Set} s a e:@val A(Some(s,a,e))=node(gate(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val;change(@rename _ _ bnd A(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e])=node(gate(RadixRAMTrie.Value s))[word a;word e]);cbn[rename map];now rewrite !bnd_lift. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(hop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(hop RadixRAMChild.Gone)[])o).
Proof. pose proof(@Bnd.erase unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite bnd_word in G. Qed.
Lemma clearing {A:Set} k x(y:term label A):W.path pos table(discard(word k)x y)(2+length k)(2+length k)(equation x y).
Proof. replace(2+length k)with((1+length k)+1)by lia;eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]. Qed.
Lemma promote {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(Old(Rw.New(Rw.Extend false)))[o]))(1+2*length k)(1+2*length k)(equation(rank(Some(Rw.widen false k)))o).
Proof. pose proof(@Rw.promote unit false k(var tt))as P0;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)Rw.pos pos Rw.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G;
 cbn[Rw.expand Rw.returned Rw.rank graft place rename sub_graph sub_term map]in G;now rewrite !rw_word in G. Qed.
Lemma inspect_fire {A:Set} beta k m x arg(o:term label A):W.path pos table(equation(node(hop RadixRAMChild.Gone)[])(node(New(Inspect beta k))[m;x;arg;o]))1 1(val_task beta k m x arg o).
Proof. apply W.one,W.firing;destruct k,beta;reflexivity. Qed.
Lemma select_head {A:Set} w rs db beta p arg(o:term label A):H.represents w rs 0 db->length p=w->number p<length rs->
 let '(k,x):=H.at_pos rs(number p)in exists n,W.path pos table(open beta(store db)(word p)arg o)n n(val_task beta k(store db)(word x)arg o)/\length x<=w/\n<=5*w+12.
Proof.
 intros M W P0;destruct(@Bnd.read unit p db(var tt)ltac:(rewrite W;exact(H.shaped M)))as[i[Tr Cost]];pose proof(H.present M p W ltac:(lia))as At;rewrite At in Tr,Cost;unfold H.meaning in Tr,Cost,At;destruct(H.at_pos rs(number p))as[k x].
 pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New(Take beta))[arg;o])Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ Tr)as G.
 cbn[Bnd.fetch graft place rename sub_graph sub_term map]in G;rewrite bnd_store,bnd_word,bnd_val in G;unfold H.tagged in G;rewrite val_view in G.
 assert(Xw:length x<=w)by(pose proof(H.bounded M p W)as Sz;rewrite At in Sz;cbn[H.tagged entry_fee length]in Sz;lia).
 exists(i+(1+(1+((1+0)+1))));split;[|split;[exact Xw|cbn[H.tagged entry_fee length]in Cost;lia]].
 eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply(@erase A [])|].
 destruct k;apply inspect_fire. Qed.
Lemma reject {A:Set} x arg m(o:term label A):W.path pos table(discard(word x)(word arg)(node(hop RadixRAMChild.Discard)[node(New Dispose)[node(New Result)[m;rank None];o]]))
 ((2+length x)+(2+length arg))((2+length x)+(2+length arg))(found m(rank None)o).
Proof. eapply W.link;[apply clearing|apply clearing]. Qed.
Lemma succeed {A:Set} x arg m(o:term label A):W.path pos table(val_task false H.Sort m(word x)(word arg)o)
 ((2+length arg)+((1+2*length x)+1))((2+length arg)+((1+2*length x)+1))(found m(rank(Some(Rw.widen false x)))o).
Proof. eapply W.link;[apply clearing|];eapply W.link;[apply promote|apply W.one,W.firing;reflexivity]. Qed.
Theorem single_rank {A:Set} w rs db p(o:term label A):Forall(I.uniform w)rs->H.represents w rs 0 db->length p=w->number p<length rs->
 exists r n,W.path pos table(open false(store db)(word p)(word[])o)n n(found(store db)(rank r)o)/\Rw.space(S w)r/\Rw.numeric r=raw_rank rs(number p)/\n<=7*w+16.
Proof.
 intros U M W P0;pose proof(@select_head A w rs db false p(word[])o M W P0)as Get;unfold raw_rank,H.head_at;destruct(H.at_pos rs(number p))as[k x]eqn:At;destruct Get as[i[Run[Wb Cost]]];destruct k.
 1:{assert(Xw:length x=w)by(eapply row_width;[exact U|exact At|discriminate]);exists(Some(Rw.widen false x)),(i+((2+0)+((1+2*length x)+1)));split;[eapply W.link;[exact Run|apply succeed]|split;[cbn[Rw.space];now rewrite Rw.wide_length,Xw|split;[cbn[Rw.numeric option_map H.abstract rank_of];now rewrite Rw.wide_value|lia]]]. }
 all:exists None,(i+((2+length x)+(2+0)));split;[eapply W.link;[exact Run|apply reject]|split;[exact I|split;[cbn[H.abstract rank_of];try destruct(number x=?0);reflexivity|lia]]]. Qed.
Definition pred_result {A:Set} x(o:term label A):=if number x=?0 then equation(node(headlib(H.New H.Stop))[])o else equation(node(headlib(H.New H.More))[word(Bits.decrement x)])o.
Lemma pred_test {A:Set} x(o:term label A):exists i,W.path pos table(equation(word x)(node(headlib(H.New H.Pred))[o]))i i(pred_result x o)/\i<=2*length x+1.
Proof. destruct(@H.predecessor unit x(var tt))as[i[Tr Cost]];pose proof(@W.transferred _ _ _ _ headlib(fun _:unit=>o)H.pos pos H.table table(fun _=>eq_refl)head_rules _ _ _ _ Tr)as G;
 unfold H.pred_answer in G;unfold pred_result;destruct(number x=?0);cbn[H.check H.stop H.more graft place rename sub_graph sub_term map]in G;rewrite !hw_word in G;exists i;auto. Qed.
Theorem application_rank {A:Set} w rs db p a(o:term label A):Forall(I.uniform w)rs->H.represents w rs 0 db->length p=w->number p<length rs->length a=w->number a<length rs->
 exists r n,W.path pos table(open true(store db)(word p)(word a)o)n n(found(store db)(rank r)o)/\Rw.space(S w)r/\Rw.numeric r=beta_rank rs(number p)(number a)/\n<=14*w+31.
Proof.
 intros U M W P0 A0 X;pose proof(@select_head A w rs db true p(word a)o M W P0)as Get;unfold beta_rank,H.head_at;destruct(H.at_pos rs(number p))as[k val0]eqn:At;destruct Get as[i[Run[Wb Cost]]];destruct k.
 - assert(Wv:length val0=w)by(eapply row_width;[exact U|exact At|discriminate]);exists(Some(Rw.widen false val0)),(i+((2+length a)+((1+2*length val0)+1)));split;[eapply W.link;[exact Run|apply succeed]|split;[cbn[Rw.space];now rewrite Rw.wide_length,Wv|split;[cbn[Rw.numeric option_map H.abstract];now rewrite Rw.wide_value|lia]]].
 - destruct(@pred_test A val0(node(New Zero)[store db;word a;o]))as[j[Tr Jc]];cbn[H.abstract];unfold pred_result in Tr;destruct(number val0=?0)eqn:Test.
   + destruct(@single_rank A w rs db a o U M A0 X)as(r&n&Next&Ws&Val&Co);exists r,(i+(j+(1+n)));split;[eapply W.link;[exact Run|];eapply W.link;[exact Tr|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Next]|split;[exact Ws|split;[exact Val|lia]]].
   + exists None,(i+(j+(1+((2+length(Bits.decrement val0))+(2+length a)))));split;[eapply W.link;[exact Run|];eapply W.link;[exact Tr|];eapply W.link;[apply W.one,W.firing;reflexivity|apply reject]|split;[exact I|split;[reflexivity|rewrite Bits.dec_length;lia]]].
 - exists None,(i+((2+length val0)+(2+length a)));split;[eapply W.link;[exact Run|apply reject]|split;[exact I|split;[reflexivity|lia]]]. Qed.
Definition controls:=[Take false;Take true;Row false;Row true;Zero;Box;Dispose;Result]++flat_map(fun b=>map(Inspect b)H.kinds)[false;true].
Definition labels:=map Old Rw.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,Rw.finite_signature|right;apply in_map];destruct c;try destruct beta;try destruct k;cbn;tauto. Qed.
Print Assumptions single_rank.
Print Assumptions application_rank.
Print Assumptions signature.
Print Assumptions finite_signature.
