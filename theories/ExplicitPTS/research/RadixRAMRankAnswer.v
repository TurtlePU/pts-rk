From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMRequests RadixRAMRequestRows RadixRAMRankPlan RadixRAMSpine RadixRAMPrepared RadixRAMPreparedFacts RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
From PTSrk.ExplicitPTS Require Import RAMParents RAMFileLayout RAMLayout RAMPlacement.
From PTSrk.ExplicitPTS Require Import TreeSpine.
From PTSrk.ExplicitPTS Require Import RecordDecision RecordContents FileBindings RAMAncestors RAMDeclarations HeadInputs.
Inductive control:Set:=WantSort|WantRaw|SortLeaf|RawLeaf|FromTarget|Compare|Bit|Finish(b:bool)|Result(b:bool).
Inductive label:Set:=Old(s:RadixRAMRequests.label)|New(c:control).
Definition elib s:=Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old s))).
Definition rk s:=elib(RadixRAMRankEval.Old s).
Definition tk s:=Old(RadixRAMRequests.bnd(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old s)))))))).
Definition word {A:Set} x:=rename Old(@RadixRAMRequests.word A x).
Definition store {A:Set} t:=rename Old(@RadixRAMRequests.store A t).
Definition rank {A:Set} r:=rename elib(@RadixRAMRankEval.rank A r).
Definition pos k:=match k with Old s=>RadixRAMRequests.pos s|New(Result _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMRequests.aux s|New WantSort=>1|New WantRaw=>2|New(Result _)=>3|New RawLeaf|New Compare=>5|_=>4 end.
Definition run {A:Set} m src heads p(o:term label A):=equation p(node(elib(RadixRAMRankEval.row Rows.Copy))[node(elib(RadixRAMRankEval.New RadixRAMRankEval.Save))[m;src;heads;o]]).
Definition ranked {A:Set} m src heads r(o:term label A):=equation(node(elib(RadixRAMRankEval.New RadixRAMRankEval.Ranked))[m;src;heads;r])o.
Definition out {A:Set} b m src heads(o:term label A):=equation(node(New(Result b))[m;src;heads])o.
Definition clear {A:Set} b x m src hd(o:term label A):=equation x(node(elib(RadixRAMRankEval.hop RadixRAMChild.Discard))[node(New(Finish b))[m;src;hd;o]]).
Definition raw {A:Set} hd t(o:term label A):=equation hd(node(rk(RadixRAMRankAccess.gate RadixRAMTrie.Read))[t;node(rk(RadixRAMRankAccess.New(RadixRAMRankAccess.Take false)))[word[];o]]).
Definition eqbits {A:Set} a b(o:term label A):=equation a(node(tk(RadixRAMToken.num(Bits.EQ true)))[b;node(tk(RadixRAMToken.New RadixRAMToken.DropValue))[o]]).
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |WantSort,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.New RadixRAMRankEval.Ranked))))=>Some(equation(v 3)(node(New SortLeaf)[v 0;v 1;v 2;v 4]))
 |WantRaw,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.New RadixRAMRankEval.Ranked))))=>Some(equation(v 3)(node(New RawLeaf)[v 0;v 1;v 2;v 4;v 5]))
 |SortLeaf,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.New RadixRAMRankWords.Absent))))))=>Some(out false(v 0)(v 1)(v 2)(v 3))
 |SortLeaf,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.New RadixRAMRankWords.Value))))))=>Some(clear true(v 0)(v 1)(v 2)(v 3)(v 4))
 |RawLeaf,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.New RadixRAMRankWords.Absent))))))=>Some(clear false(v 3)(v 0)(v 1)(v 2)(v 4))
 |RawLeaf,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.New RadixRAMRankWords.Value))))))=>Some(raw(v 3)(v 4)(node(New FromTarget)[v 1;v 2;v 0;v 5]))
 |FromTarget,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.New RadixRAMRankAccess.Result)))))=>Some(equation(v 1)(node(New Compare)[v 2;v 3;v 0;v 4;v 5]))
 |Compare,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.New RadixRAMRankWords.Absent))))))=>Some(clear false(v 3)(v 0)(v 1)(v 2)(v 4))
 |Compare,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.New RadixRAMRankWords.Value))))))=>Some(eqbits(v 4)(v 0)(node(New Bit)[v 1;v 2;v 3;v 5]))
 |Bit,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.New(RadixRAMToken.Answer b))))))))))))))))))))))=>Some(out b(v 0)(v 1)(v 2)(v 3))
 |Finish b,Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))))))))))))))))=>Some(out b(v 0)(v 1)(v 2)(v 3))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMRequests.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMRequests.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;try reflexivity;repeat match goal with
 |x:RadixRAMRequests.label|-_=>destruct x;try reflexivity|x:RadixRAMSpine.label|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.label|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.label|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.label|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.label|-_=>destruct x;try reflexivity|x:RadixRAMHeads.label|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.label|-_=>destruct x;try reflexivity|x:RadixRAMSource.label|-_=>destruct x;try reflexivity|x:RadixRAMStatements.label|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.label|-_=>destruct x;try reflexivity|x:RadixRAMEvents.label|-_=>destruct x;try reflexivity|x:RadixRAMProof.label|-_=>destruct x;try reflexivity|x:RadixRAMBindings.label|-_=>destruct x;try reflexivity|x:RadixRAMCast.label|-_=>destruct x;try reflexivity|x:RadixRAMMark.label|-_=>destruct x;try reflexivity|x:RadixRAMBranch.label|-_=>destruct x;try reflexivity|x:RadixRAMContract.label|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.label|-_=>destruct x;try reflexivity|x:RadixRAMPrefix.label|-_=>destruct x;try reflexivity|x:RadixRAMToken.label|-_=>destruct x;try reflexivity|x:RadixRAMIndex.label|-_=>destruct x;try reflexivity|x:RadixRAMCursor.label|-_=>destruct x;try reflexivity
 |x:RadixRAMArithmetic.label|-_=>destruct x;try reflexivity|x:RadixRAMPaths.label|-_=>destruct x;try reflexivity|x:RadixRAMLiteral.label|-_=>destruct x;try reflexivity|x:RadixRAMLocal.label|-_=>destruct x;try reflexivity|x:RadixRAMChild.label|-_=>destruct x;try reflexivity
 |x:RadixRAMBuild.label|-_=>destruct x;try reflexivity|x:RadixRAMTrie.label|-_=>destruct x;try reflexivity|x:I.label|-_=>destruct x;try reflexivity|x:X.label|-_=>destruct x;try reflexivity|x:B.label|-_=>destruct x;try reflexivity|x:T.label|-_=>destruct x;try reflexivity
 |x:S.label|-_=>destruct x;try reflexivity|x:S.F.label|-_=>destruct x;try reflexivity|x:Bits.label|-_=>destruct x;try reflexivity|x:Rows.label|-_=>destruct x;try reflexivity|x:Rows.local|-_=>destruct x;try reflexivity
 |x:B.control|-_=>destruct x;try reflexivity|x:RadixRAMToken.control|-_=>destruct x;try reflexivity|x:RadixRAMRequests.control|-_=>destruct x;try reflexivity|x:RadixRAMSpine.control|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.control|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.control|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.control|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.control|-_=>destruct x;try reflexivity|x:RadixRAMHeads.control|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.control|-_=>destruct x;try reflexivity|x:RadixRAMSource.control|-_=>destruct x;try reflexivity|x:RadixRAMStatements.control|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.control|-_=>destruct x;try reflexivity|x:RadixRAMEvents.control|-_=>destruct x;try reflexivity|x:RadixRAMBindings.control|-_=>destruct x;try reflexivity|x:RadixRAMProof.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.control|-_=>destruct x;try reflexivity|x:RadixRAMTrie.control|-_=>destruct x;try reflexivity|x:RadixRAMArithmetic.control|-_=>destruct x;try reflexivity|x:Bits.op|-_=>destruct x;try reflexivity|x:RadixRAMBranch.control|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.control|-_=>destruct x;try reflexivity|x:RadixRAMCursor.control|-_=>destruct x;try reflexivity|x:RadixRAMChild.control|-_=>destruct x;try reflexivity|x:RadixRAMBuild.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.kind|-_=>destruct x;try reflexivity|x:RadixRAMRequests.count|-_=>destruct x;try reflexivity|x:RadixRAMRequests.guard|-_=>destruct x;try reflexivity|x:control|-_=>destruct x;try reflexivity end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:RadixRAMProof.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:RadixRAMHeads.kind|-_=>destruct k|x:R.symbol|-_=>destruct x;try reflexivity|k:Datatypes.comparison|-_=>destruct k|x:RadixRAMSource.template|-_=>destruct x;try reflexivity|x:ClosedTarget.op|-_=>destruct x;try reflexivity end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMRequests.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMRequests.pos pos RadixRAMRequests.aux aux RadixRAMRequests.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMRequests.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Definition controls:=[WantSort;WantRaw;SortLeaf;RawLeaf;FromTarget;Compare;Bit;Finish true;Finish false;Result true;Result false].
Definition labels:=map Old RadixRAMRequests.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMRequests.finite_signature|right;apply in_map];destruct c;try destruct b;cbn;tauto. Qed.
Lemma eval_rules x y:table(elib x)(elib y)=option_map(place elib)(RadixRAMRankEval.table x y).
Proof. unfold elib;rewrite inherited,RadixRAMRequests.inherited,RadixRAMSpine.inherited,RadixRAMPrepared.inherited;destruct(RadixRAMRankEval.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma access_rules x y:table(rk x)(rk y)=option_map(place rk)(RadixRAMRankAccess.table x y).
Proof. unfold rk;rewrite eval_rules,RadixRAMRankEval.inherited;destruct(RadixRAMRankAccess.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Definition bnd s:=Old(RadixRAMRequests.bnd s).
Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(RadixRAMBindings.table x y).
Proof. unfold bnd;rewrite inherited,RadixRAMRequests.bnd_rules;destruct(RadixRAMBindings.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma token_rules x y:table(tk x)(tk y)=option_map(place tk)(RadixRAMToken.table x y).
Proof. unfold tk;rewrite inherited,RadixRAMRequests.bnd_rules,RadixRAMBindings.inherited,RadixRAMCast.inherited,RadixRAMMark.inherited,RadixRAMBranch.inherited,RadixRAMContract.inherited,RadixRAMSubstitute.inherited,RadixRAMPrefix.inherited;destruct(RadixRAMToken.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,RadixRAMRequests.word,RadixRAMSpine.word,RadixRAMRankEval.word,RadixRAMRankAccess.word,RadixRAMRankWords.word,RadixRAMHeads.word,RadixRAMSourceBank.word,RadixRAMSource.word,RadixRAMStatements.word,RadixRAMScopeRun.word,RadixRAMBindings.word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMLocal.word,RadixRAMChild.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma eval_word {A B0:Set} k(f:A->term label B0):sub_term f(rename elib(@RadixRAMRankEval.word A k))=word k. Proof. word_proof k. Qed.
Lemma eval_lift {A:Set} k:rename elib(@RadixRAMRankEval.word A k)=word k. Proof. word_proof k. Qed.
Lemma access_word {A B0:Set} k(f:A->term label B0):sub_term f(rename rk(@RadixRAMRankAccess.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_word {A B0:Set} k(f:A->term label B0):sub_term f(rename bnd(@RadixRAMBindings.word A k))=word k. Proof. word_proof k. Qed.
Lemma token_word {A B0:Set} k(f:A->term label B0):sub_term f(rename tk(@RadixRAMToken.word A k))=word k. Proof. word_proof k. Qed.
Definition gate k:=bnd(RadixRAMBindings.gate k).
Definition val {A:Set} x:=rename bnd(@RadixRAMBindings.val A x).
Definition pure_store {A:Set} t:=rename bnd(@RadixRAMBindings.store A t).
Lemma bnd_lift {A:Set} k:rename bnd(@RadixRAMBindings.word A k)=word k. Proof. word_proof k. Qed.
Lemma bnd_val {A D0:Set} x(f:A->term label D0):sub_term f(rename bnd(@RadixRAMBindings.val A x))=val x.
Proof. unfold val;destruct x as[[[s a]e]|];[change(sub_term f(rename bnd(node(RadixRAMBindings.gate(RadixRAMTrie.Value s))[RadixRAMBindings.word a;RadixRAMBindings.word e]))=rename bnd(node(RadixRAMBindings.gate(RadixRAMTrie.Value s))[RadixRAMBindings.word a;RadixRAMBindings.word e]));cbn[rename sub_term map];now rewrite !bnd_word,!bnd_lift|reflexivity]. Qed.
Lemma bnd_store {A D0:Set} t(f:A->term label D0):sub_term f(rename bnd(@RadixRAMBindings.store A t))=pure_store t.
Proof. unfold pure_store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename bnd(node(RadixRAMBindings.gate RadixRAMTrie.Tip)[RadixRAMBindings.val(Some(s,a,e))]))=node(gate RadixRAMTrie.Tip)[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite bnd_val.
 - change(sub_term f(rename bnd(node(RadixRAMBindings.gate RadixRAMTrie.Pair)[RadixRAMBindings.store l;RadixRAMBindings.store r]))=node(gate RadixRAMTrie.Pair)[rename bnd(RadixRAMBindings.store l);rename bnd(RadixRAMBindings.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.
Lemma eval_store {A B0:Set} t(f:A->term label B0):sub_term f(rename elib(@RadixRAMRankEval.store A t))=store t.
Proof. unfold RadixRAMRankEval.store;rewrite rename_twice;change(sub_term f(rename bnd(@RadixRAMBindings.store A t))=store t);rewrite bnd_store;unfold pure_store,store,RadixRAMRequests.store,RadixRAMSpine.store,RadixRAMBindings.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma access_store {A B0:Set} t(f:A->term label B0):sub_term f(rename rk(@RadixRAMRankAccess.store A t))=store t.
Proof. rewrite <-(@eval_store A B0 t f);unfold RadixRAMRankEval.store,RadixRAMRankAccess.store;rewrite !rename_twice;reflexivity. Qed.
Lemma eval_rank {A B0:Set} r(f:A->term label B0):sub_term f(rename elib(@RadixRAMRankEval.rank A r))=rank r.
Proof. destruct r;cbn[RadixRAMRankEval.rank rank rename sub_term map];now rewrite ?eval_word,?eval_lift. Qed.
Lemma access_rank {A B0:Set} r(f:A->term label B0):sub_term f(rename rk(@RadixRAMRankAccess.rank A r))=rank r.
Proof. destruct r;cbn[RadixRAMRankAccess.rank RadixRAMRankEval.rank rank rename sub_term map];now rewrite ?access_word,?eval_lift. Qed.
Lemma clean {A:Set} b k m src hd(o:term label A):W.path pos table(clear b(word k)m src hd o)(2+length k)(2+length k)(out b m src hd o).
Proof. pose proof(@RadixRAMBindings.erase unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New(Finish b))[m;src;hd;o])RadixRAMBindings.pos pos RadixRAMBindings.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite bnd_word in G;replace(2+length k)with((1+length k)+1)by lia;eapply W.link;[exact G|apply W.one,W.firing;reflexivity]. Qed.
Lemma digits {A:Set} p q m src hd(o:term label A):exists n,W.path pos table(eqbits(word p)(word q)(node(New Bit)[m;src;hd;o]))n n(out(number p=?number q)m src hd o)/\n<=4*length p+length q+6.
Proof. destruct(@RadixRAMToken.numeric unit p q(var tt))as[i[Tr Cost]];pose proof(@W.transferred _ _ _ _ tk(fun _:unit=>node(New Bit)[m;src;hd;o])RadixRAMToken.pos pos RadixRAMToken.table table(fun _=>eq_refl)token_rules _ _ _ _ Tr)as G;
 cbn[RadixRAMToken.digits RadixRAMToken.answer graft place rename sub_graph sub_term map]in G;rewrite !token_word in G;exists(i+1);split;[eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|lia]. Qed.
Definition present {X}(x:option X):=match x with None=>false|Some _=>true end.
Definition matches(x y:option nat):=match x,y with Some a,Some b=>a=?b|_,_=>false end.
Lemma sort_answer {A:Set} w m src hd r(o:term label A):RadixRAMRankWords.space(S w)r->exists n,W.path pos table(ranked m src hd(rank r)(node(New WantSort)[o]))n n(out(present r)m src hd o)/\n<=w+5.
Proof. intros Width;destruct r as[k|].
 - exists(1+(1+(2+length k)));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;cbn[rank RadixRAMRankEval.rank rename map];rewrite eval_lift;reflexivity|apply clean]|cbn[RadixRAMRankWords.space]in Width;lia].
 - exists(1+1);split;[eapply W.link;[apply W.one,W.firing;reflexivity|apply W.one,W.firing;reflexivity]|lia]. Qed.
Lemma raw_answer {A:Set} w rs db m src r t(o:term label A):Forall(I.uniform w)rs->RadixRAMHeads.represents w rs 0 db->length t=w->number t<length rs->RadixRAMRankWords.space(S w)r->
 exists n,W.path pos table(ranked m src(store db)(rank r)(node(New WantRaw)[word t;o]))n n(out(matches(RadixRAMRankWords.numeric r)(RadixRAMRankAccess.raw_rank rs(number t)))m src(store db)o)/\n<=13*w+38.
Proof.
 intros U M Wt Xt Wr;destruct r as[v|];[|exists(1+(1+(2+length t)));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|apply clean]|lia]].
 cbn[RadixRAMRankWords.space]in Wr;set(ret:=node(New FromTarget)[m;src;word v;o]);destruct(@RadixRAMRankAccess.single_rank unit w rs db t(var tt)U M Wt Xt)as(s&i&Tr&Ws&Val&Cost).
 pose proof(@W.transferred _ _ _ _ rk(fun _:unit=>ret)RadixRAMRankAccess.pos pos RadixRAMRankAccess.table table(fun _=>eq_refl)access_rules _ _ _ _ Tr)as G;cbn[RadixRAMRankAccess.open RadixRAMRankAccess.found graft place rename sub_graph sub_term map]in G;rewrite !access_store,!access_word,access_rank in G.
 assert(Head:W.path pos table(ranked m src(store db)(rank(Some v))(node(New WantRaw)[word t;o]))(1+1)(1+1)(raw(store db)(word t)ret)).
 { eapply W.link;[apply W.one,W.firing;reflexivity|];apply W.one,W.firing;cbn[rank RadixRAMRankEval.rank rename map];rewrite eval_lift;reflexivity. }
 rewrite <-Val;destruct s as[s|];cbn[RadixRAMRankWords.space]in Ws.
 - destruct(@digits A v s m src(store db)o)as[j[Cmp C]];exists((1+1)+(i+(1+(1+j))));split;[eapply W.link;[exact Head|];eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;cbn[rank RadixRAMRankEval.rank rename map];rewrite eval_lift;reflexivity|exact Cmp]|lia].
 - exists((1+1)+(i+(1+(1+(2+length v)))));split;[eapply W.link;[exact Head|];eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|apply clean]|lia]. Qed.
Definition request {A:Set}(target:option(list bool))(o:term label A):=match target with None=>node(New WantSort)[o]|Some t=>node(New WantRaw)[word t;o]end.
Definition result rs (target:option(list bool))(r:option nat):=match target with None=>present r|Some t=>matches r(RadixRAMRankAccess.raw_rank rs(number t))end.
Theorem proof_guard {U:Set} w rs rawdb headdb srcdb ps file g G c p env L:let xs:=map I.decoded rs in let D:=file_indices xs(entries file)in
 RadixRAMBuild.registered w rs rawdb->Forall(I.uniform w)rs->length rs<2^w->RadixRAMHeads.represents w rs 0 headdb->RadixRAMSourceBank.represents w(source xs D)srcdb->
 Forall(fun k=>length k=w)ps->map number ps=RadixRAMSourceBank.expected_sites xs file->(forall k,length k=w->RadixRAMSourceBank.occupied k srcdb<->In k ps)->
 framed_region xs->holds_global xs D g G->RAMDeclarations.slots xs p env->HeadInputs.sources xs env L->placed xs p(proof_node c)->scoped_code g(length env)c=true->
 RadixRAMRankPlan.follows(RadixRAMEvents.code_plan xs p c)(RadixRAMEvents.file_plan xs 0 file)->forall k target(o:term label U),RadixRAMRankEval.location p w k->
 (forall x,target=Some x->length x=w/\number x<length rs)->
 exists n,W.path pos table(run(store rawdb)(store srcdb)(store headdb)(word k)(request target o))n n
 (out(result rs target(rank_value(rank_expression(classifier(plan_code c(length env)L G)))))(store rawdb)(store srcdb)(store headdb)o)/\
 n<=rank_nodes(rank_expression(classifier(plan_code c(length env)L G)))*(143*w+278).
Proof.
 intros xs D M U0 Size Hd Db Keys Count Domain Frame Glob Slots Heads X Sc Sub k target o Loc T.
 destruct(@RadixRAMRankPlan.proof_rank unit w rs rawdb headdb srcdb ps file g G c p env L M U0 Size Hd Db Keys Count Domain Frame Glob Slots Heads X Sc Sub k(var tt)Loc)as(r&i&Tr&Widths&Law&Cost).
 pose proof(@W.transferred _ _ _ _ elib(fun _:unit=>request target o)RadixRAMRankEval.pos pos RadixRAMRankEval.table table(fun _=>eq_refl)eval_rules _ _ _ _ Tr)as Q0.
 cbn[RadixRAMRankEval.run RadixRAMRankEval.act RadixRAMRankEval.done fst snd graft place rename sub_graph sub_term map]in Q0;rewrite !eval_store,eval_word,eval_rank in Q0.
 assert(Pos:0<rank_nodes(rank_expression(classifier(plan_code c(length env)L G))))by(destruct(rank_expression(classifier(plan_code c(length env)L G)));cbn;lia).
 destruct target as[t|].
 - destruct(T t eq_refl)as[Wt At];destruct(@raw_answer U w rs headdb(store rawdb)(store srcdb)r t o U0 Hd Wt At Widths)as[j[A0 C0]].
   exists(i+j);split;[cbn[result];rewrite <-Law;eapply W.link;[exact Q0|exact A0]|nia].
 - destruct(@sort_answer U w(store rawdb)(store srcdb)(store headdb)r o Widths)as[j[A0 C0]].
   exists(i+j);split;[cbn[result];rewrite <-Law;replace(present(RadixRAMRankWords.numeric r))with(present r)by(destruct r;reflexivity);eapply W.link;[exact Q0|exact A0]|nia]. Qed.
Print Assumptions proof_guard.
Print Assumptions raw_answer.
Print Assumptions signature.
Print Assumptions finite_signature.
