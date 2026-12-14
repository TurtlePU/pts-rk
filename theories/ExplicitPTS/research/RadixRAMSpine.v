From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMPrepared RadixRAMPreparedFacts RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
From PTSrk.ExplicitPTS Require Import RAMParents RAMFileLayout RAMLayout RAMPlacement.
From PTSrk.ExplicitPTS Require Import TreeSpine.
Inductive control:Set:=Open|Loop|Start|Step|Got|First|Second|Third|Pair|Nil|Cons|Bag|Tasks.
Inductive label:Set:=Old(s:RadixRAMPrepared.label)|New(c:control).
Definition vlib s:=Old(RadixRAMPrepared.Old(RadixRAMRankEval.vlib s)).
Definition loc s:=vlib(RadixRAMSource.loc s).
Definition zlib s:=Old(RadixRAMPrepared.zlib s).
Definition word {A:Set} x:=rename zlib(@RadixRAMBuild.word A x).
Definition store {A:Set} t:=rename loc(@RadixRAMLocal.store A t).
Definition marks {A:Set} nr:=rename zlib(@RadixRAMBuild.marks A nr).
Definition fields {A:Set} ls:=rename loc(@RadixRAMLocal.fields A ls).
Fixpoint ids {A:Set}(xs:list(list bool)):term label A:=match xs with []=>node(New Nil)[]|p::rs=>node(New Cons)[word p;ids rs]end.
Definition pos k:=match k with Old s=>RadixRAMPrepared.pos s|New Start|New Step|New Nil|New Cons|New Bag|New Tasks=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMPrepared.aux s|New Open|New Got=>1|New Start|New Second|New Pair=>3|New Step|New Tasks=>5|New Loop|New Bag=>6
 |New First|New Cons=>2|New Third=>4|New Nil=>0 end.
Definition offsets(initial:bool):=if initial then [RadixRAMLocal.C1;RadixRAMLocal.C2]else[RadixRAMLocal.C0;RadixRAMLocal.C1].
Definition schedule {A:Set} initial:=rename loc(@RadixRAMLocal.schedule A(offsets initial)).
Definition gather {A:Set} initial raw p(o:term label A):=equation(schedule initial)(node(loc(RadixRAMLocal.New RadixRAMLocal.Each))[raw;p;node(New Got)[o]]).
Definition walk {A:Set} ms raw p target acc bag(o:term label A):=equation ms(node(New Loop)[raw;p;target;acc;bag;o]).
Definition pair {A:Set} state p q(raw:term label A):=equation state(node(New Pair)[p;q;raw]).
Definition output {A:Set} raw p target acc bag(o:term label A):=equation(node(New Tasks)[raw;p;target;acc;bag])o.
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |Open,Old(RadixRAMPrepared.New(RadixRAMPrepared.Ready true))=>Some(gather true(v 0)(v 5)(node(New Start)[v 7;node(New Bag)[v 1;v 2;v 3;v 4;v 6;v 8];v 9]))
 |Got,Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.Packed)))))))))))))))))))))))))=>Some(equation(v 1)(node(New First)[v 0;v 2]))
 |First,Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons)))))))))))))))))))))))))=>Some(equation(v 1)(node(New Second)[v 0;v 2;v 3]))
 |Second,Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons)))))))))))))))))))))))))=>Some(equation(v 1)(node(New Third)[v 2;v 0;v 3;v 4]))
 |Third,Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil)))))))))))))))))))))))))=>Some(pair(v 3)(v 0)(v 1)(v 2))
 |Pair,New Start=>Some(walk(v 0)(v 5)(v 3)(v 4)(node(New Nil)[])(v 1)(v 2))
 |Pair,New Step=>Some(walk(v 0)(v 7)(v 6)(v 1)(node(New Cons)[v 5;v 2])(v 3)(v 4))
 |Loop,Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.New B.Base)))))))))))))))))))))))))))))))=>Some(output(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))
 |Loop,Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.New B.Tick)))))))))))))))))))))))))))))))=>Some(gather false(v 1)(v 2)(node(New Step)[v 0;v 3;v 4;v 5;v 6]))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMPrepared.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMPrepared.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;try reflexivity;repeat match goal with
 |x:RadixRAMPrepared.label|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMRankAccess.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMRankWords.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMHeads.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMSourceBank.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMSource.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMStatements.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMScopeRun.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMEvents.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMProof.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMBindings.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMCast.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMMark.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMBranch.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMContract.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMSubstitute.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMPrefix.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMToken.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMIndex.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMCursor.label|-_=>destruct x;try reflexivity;try reflexivity
 |x:RadixRAMArithmetic.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMPaths.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMLiteral.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMLocal.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMChild.label|-_=>destruct x;try reflexivity;try reflexivity
 |x:RadixRAMBuild.label|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMTrie.label|-_=>destruct x;try reflexivity;try reflexivity|x:I.label|-_=>destruct x;try reflexivity;try reflexivity|x:X.label|-_=>destruct x;try reflexivity;try reflexivity|x:B.label|-_=>destruct x;try reflexivity;try reflexivity|x:T.label|-_=>destruct x;try reflexivity;try reflexivity
 |x:S.label|-_=>destruct x;try reflexivity;try reflexivity|x:S.F.label|-_=>destruct x;try reflexivity;try reflexivity|x:Bits.label|-_=>destruct x;try reflexivity;try reflexivity|x:Rows.label|-_=>destruct x;try reflexivity;try reflexivity|x:Rows.local|-_=>destruct x;try reflexivity;try reflexivity
 |x:B.control|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.control|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMRankAccess.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMRankWords.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMHeads.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMSourceBank.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMSource.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMStatements.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMScopeRun.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMEvents.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMBindings.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMProof.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMLocal.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMTrie.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMArithmetic.control|-_=>destruct x;try reflexivity;try reflexivity|x:Bits.op|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMBranch.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMSubstitute.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMCursor.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMChild.control|-_=>destruct x;try reflexivity;try reflexivity|x:RadixRAMBuild.control|-_=>destruct x;try reflexivity;try reflexivity|x:control|-_=>destruct x;try reflexivity;try reflexivity end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:RadixRAMProof.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:RadixRAMHeads.kind|-_=>destruct k|x:R.symbol|-_=>destruct x;try reflexivity;try reflexivity|k:Datatypes.comparison|-_=>destruct k|x:RadixRAMSource.template|-_=>destruct x;try reflexivity;try reflexivity|x:ClosedTarget.op|-_=>destruct x;try reflexivity;try reflexivity end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMPrepared.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMPrepared.pos pos RadixRAMPrepared.aux aux RadixRAMPrepared.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMPrepared.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Definition controls:=[Open;Loop;Start;Step;Got;First;Second;Third;Pair;Nil;Cons;Bag;Tasks].
Definition labels:=map Old RadixRAMPrepared.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMPrepared.finite_signature|right;apply in_map];destruct c;cbn;tauto. Qed.
Lemma v_rules x y:table(vlib x)(vlib y)=option_map(place vlib)(RadixRAMSource.table x y).
Proof. unfold vlib;rewrite inherited,RadixRAMPrepared.inherited,RadixRAMRankEval.v_rules;destruct(RadixRAMSource.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma loc_rules x y:table(loc x)(loc y)=option_map(place loc)(RadixRAMLocal.table x y).
Proof. unfold loc;rewrite v_rules,RadixRAMSource.loc_rules;destruct(RadixRAMLocal.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma loc_word {A D0:Set} k(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.word A k))=word k.
Proof. unfold RadixRAMLocal.word,RadixRAMChild.word,word,RadixRAMBuild.word;induction k as[|a k IH];cbn[stream datum rename sub_term map];now rewrite ?IH. Qed.
Lemma loc_lift {A:Set} k:rename loc(@RadixRAMLocal.word A k)=word k.
Proof. unfold RadixRAMLocal.word,RadixRAMChild.word,word,RadixRAMBuild.word;induction k as[|a k IH];cbn[stream datum rename map];now rewrite ?IH. Qed.
Definition val {A:Set} x:=rename loc(@RadixRAMLocal.val A x).
Lemma loc_val {A D0:Set} x(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.val A x))=val x.
Proof. unfold val;destruct x as[[[s a]e]|];[rewrite !RadixRAMLocal.val_view;cbn[rename sub_term map];now rewrite !loc_word,!loc_lift|reflexivity]. Qed.
Lemma loc_store {A D0:Set} t(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename loc(node(RadixRAMLocal.tr RadixRAMTrie.Tip)[RadixRAMLocal.val(Some(s,a,e))]))=node(loc(RadixRAMLocal.tr RadixRAMTrie.Tip))[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite loc_val.
 - change(sub_term f(rename loc(node(RadixRAMLocal.tr RadixRAMTrie.Pair)[RadixRAMLocal.store l;RadixRAMLocal.store r]))=node(loc(RadixRAMLocal.tr RadixRAMTrie.Pair))[rename loc(RadixRAMLocal.store l);rename loc(RadixRAMLocal.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.
Lemma loc_fields {A D0:Set} ls(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.fields A ls))=fields ls.
Proof. unfold fields;induction ls;[reflexivity|];cbn[RadixRAMLocal.fields rename sub_term map];now rewrite loc_word,loc_lift,IHls. Qed.
Lemma pair_fields {A:Set} a b:@fields A[a;b]=node(loc(RadixRAMLocal.New RadixRAMLocal.FieldsCons))[word a;node(loc(RadixRAMLocal.New RadixRAMLocal.FieldsCons))[word b;node(loc(RadixRAMLocal.New RadixRAMLocal.FieldsNil))[]]].
Proof. unfold fields;cbn[RadixRAMLocal.fields rename map];now rewrite !loc_lift. Qed.
Lemma lookup {A:Set} w rs raw p initial(o:term label A):RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length p=w->S(number p)<2^w->
 exists l r n,W.path pos table(gather initial(store raw)(word p)o)n n(pair o(word l)(word r)(store raw))/\
 length l=w/\length r=w/\number l=child(map I.decoded rs)(number p)(if initial then 1 else 0)/\
 number r=child(map I.decoded rs)(number p)(if initial then 2 else 1)/\n<=85*w+145.
Proof. intros M U W0 Size;destruct(@RadixRAMProof.Fields.direct_fields unit w rs raw(number p)p(offsets initial)(var tt)M U W0 eq_refl Size ltac:(destruct initial;repeat constructor))as(ws&i&Path&W&Num&Cost).
 pose proof(@W.transferred _ _ _ _ loc(fun _:unit=>node(New Got)[o])RadixRAMLocal.pos pos RadixRAMLocal.table table(fun _=>eq_refl)loc_rules _ _ _ _ Path)as G.
 cbn[RadixRAMLocal.each RadixRAMLocal.packed graft place rename sub_graph sub_term map]in G;rewrite !loc_store,loc_word,loc_fields in G.
 assert(Sched:sub_term(fun _:unit=>node(New Got)[o])(rename loc(@RadixRAMLocal.schedule unit(offsets initial)))=schedule initial)by(destruct initial;reflexivity);rewrite Sched in G.
 destruct ws as[|a[|b[|c rest]]];destruct initial;cbn[offsets RadixRAMLocal.offset map]in Num;try discriminate;injection Num as X Y;rewrite pair_fields in G.
 all:exists a,b,(i+(1+(1+(1+1))));split;
 [eapply W.link;[exact G|];do 3(eapply W.link;[apply W.one,W.firing;reflexivity|]);apply W.one,W.firing;reflexivity|].
 all:assert(Wa:length a=w)by(rewrite Forall_forall in W;apply W;cbn;auto);assert(Wb:length b=w)by(rewrite Forall_forall in W;apply W;cbn;auto);
 split;[exact Wa|split;[exact Wb|split;[exact X|split;[exact Y|cbn[offsets length]in Cost;lia]]]]. Qed.
Fixpoint domains xs p n:=match n with 0=>[]|S j=>child xs p 0::domains xs(child xs p 1)j end.
Lemma domains_correct xs D a n:forall p,forallb (fun k=>TreeSpine.own xs D a(sort_test k))(domains xs p n)=TreeSpine.rank_bits xs D a p n.
Proof. induction n;intro p;[reflexivity|cbn[domains forallb];rewrite IHn,TreeSpine.rank_cons;reflexivity]. Qed.
Lemma within rs p x:placed(map I.decoded rs)p x->p<length rs.
Proof. intro X;pose proof(located_size _ _ _ X)as N;rewrite length_map in N;pose proof(nonempty_size x);lia. Qed.
Lemma marks_succ {A:Set} n:@marks A(S n)=node(zlib(RadixRAMBuild.ind(I.Old(X.Old(B.New B.Tick)))))[marks n].
Proof. unfold marks,RadixRAMBuild.marks;rewrite !rename_twice;reflexivity. Qed.
Theorem spine {A:Set} w rs raw ds e:RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->
 forall p target acc bag(o:term label A),length p=w->placed(map I.decoded rs)(number p)(proof_node(TreeSpine.nest ds e))->
 exists final ranks n,W.path pos table(walk(marks(length ds))(store raw)(word p)target(ids acc)bag o)n n
 (output(store raw)(word final)target(ids(rev ranks++acc))bag o)/\length final=w/\number final=TreeSpine.position(map I.decoded rs)(number p)(length ds)/\
 Forall(fun k=>length k=w)ranks/\map number ranks=domains(map I.decoded rs)(number p)(length ds)/\n<=(length ds+1)*(85*w+150).
Proof. intros M U Size;induction ds as[|d ds IH];intros p target acc bag o W0 X.
 - exists p,[],1;split;[apply W.one,W.firing;reflexivity|split;[exact W0|split;[reflexivity|split;[constructor|split;[reflexivity|cbn[length];lia]]]]].
 - cbn[length];rewrite marks_succ;set(k:=node(New Step)[marks(length ds);target;ids acc;bag;o]).
   destruct(@lookup A w rs raw p false k M U W0 ltac:(pose proof(@within _ _ _ X);lia))as(l&r&i&Trace&Lw&Rw0&Ln&Rn&Cost).
   cbn[TreeSpine.nest]in X;pose proof(located_child _ _ _ 1(proof_node(TreeSpine.nest ds e))X eq_refl)as Y;rewrite <-Rn in Y.
   destruct(IH r target(l::acc)bag o Rw0 Y)as(z&ps&j&Go&Zw&Zn&Widths&Ns&Charge);exists z,(l::ps),(1+(i+(1+j)));split.
   + cbn[rev];rewrite <-app_assoc;cbn[List.app];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Trace|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Go].
   + split;[exact Zw|split;[unfold TreeSpine.position;rewrite Nat.iter_succ_r,Rn in *;exact Zn|split;[now constructor|split;[cbn[domains map];now rewrite Ln,Ns,Rn|lia]]]]. Qed.
Definition pack {A:Set} c src ps env heads(a:term label A):=node(New Bag)[c;src;ps;env;heads;a].
Definition enter {A:Set} raw c src ps env zero heads n a(o:term label A):=equation(node(Old(RadixRAMPrepared.New(RadixRAMPrepared.Ready true)))[raw;c;src;ps;env;zero;heads;marks n;a])(node(New Open)[o]).
Theorem tree_tasks {A:Set} w rs raw ds e T0 zero c src ps env heads a(o:term label A):RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->
 length zero=w->number zero=0->placed(map I.decoded rs)0(library_node(next_entry empty_lib(TreeSpine.nest ds e)T0))->
 exists final target ranks n,W.path pos table(enter(store raw)c src ps env(word zero)heads(length ds)a o)n n
 (output(store raw)(word final)(word target)(ids(rev ranks))(pack c src ps env heads a)o)/\
 length final=w/\number final=TreeSpine.position(map I.decoded rs)(child(map I.decoded rs)0 1)(length ds)/\
 length target=w/\number target=child(map I.decoded rs)0 2/\Forall(fun k=>length k=w)ranks/\map number ranks=domains(map I.decoded rs)(child(map I.decoded rs)0 1)(length ds)/\
 n<=(length ds+2)*(85*w+150).
Proof. intros M U Size W0 Z X;set(bag:=pack c src ps env heads a);set(k:=node(New Start)[marks(length ds);bag;o]).
 destruct(@lookup A w rs raw zero true k M U W0 ltac:(pose proof(@within _ _ _ X);lia))as(l&r&i&Trace&Lw&Rw0&Ln&Rn&Cost);rewrite Z in Ln,Rn.
 pose proof(located_child _ _ _ 1(proof_node(TreeSpine.nest ds e))X eq_refl)as Y;rewrite <-Ln in Y.
 destruct(@spine A w rs raw ds e M U Size l(word r)[]bag o Lw Y)as(z&ranks&j&Go&Zw&Zn&Widths&Ns&Charge);rewrite app_nil_r in Go.
 exists z,r,ranks,(1+(i+(1+j)));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Trace|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Go]|].
 rewrite Ln in Zn,Ns;split;[exact Zw|split;[exact Zn|split;[exact Rw0|split;[exact Rn|split;[exact Widths|split;[exact Ns|lia]]]]]]. Qed.
Print Assumptions tree_tasks.
Print Assumptions domains_correct.
Print Assumptions signature.
Print Assumptions finite_signature.
