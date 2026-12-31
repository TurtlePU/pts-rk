From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMRankAnswer RadixRAMRequests RadixRAMRequestRows RadixRAMRankPlan RadixRAMSpine RadixRAMPrepared RadixRAMPreparedFacts RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
From PTSrk.ExplicitPTS Require Import RAMParents RAMFileLayout RAMLayout RAMPlacement.
From PTSrk.ExplicitPTS Require Import TreeSpine.
From PTSrk.ExplicitPTS Require Import RecordDecision RecordContents FileBindings RAMAncestors RAMDeclarations HeadInputs.
Inductive destination(X:Type):=single(q:X)|product(l r:X).
Arguments single {_}. Arguments product {_}.
Inductive control:Set:=Save|Reply|Record|RankOnly|Resume|Raw|Virtual|Borrow(k:RadixRAMSource.descriptor).
Inductive label:Set:=Old(s:RadixRAMRankAnswer.label)|New(c:control).
Definition bnd s:=Old(RadixRAMRankAnswer.bnd s).
Definition gate x:=bnd(RadixRAMBindings.gate x).
Definition pos k:=match k with Old s=>RadixRAMRankAnswer.pos s|New Raw|New Virtual|New(Borrow _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMRankAnswer.aux s|New Save|New Reply|New RankOnly=>5|New Record=>6|New Resume|New Virtual=>2|New Raw=>1|New(Borrow _)=>7 end.
Definition word {A:Set} x:=rename Old(@RadixRAMRankAnswer.word A x).
Definition store {A:Set} t:=rename Old(@RadixRAMRankAnswer.store A t).
Definition val {A:Set} x:=rename bnd(@RadixRAMBindings.val A x).
Definition task(A:Set):Type:=(term label A*term label A)%type.
Definition act {A:Set}(xs:task A):=equation(fst xs)(snd xs).
Definition discard {A:Set} p(z:task A):task A:=(p,node(bnd(RadixRAMBindings.drop RadixRAMChild.Discard))[node(New Resume)[fst z;snd z]]).
Definition target {A:Set}(d:destination(list bool)):term label A:=match d with single x=>node(New Raw)[word x]|product l r=>node(New Virtual)[word l;word r]end.
Definition resolve {A:Set} m src hd p dest(o:term label A):=equation p(node(bnd(RadixRAMBindings.row Rows.Copy))[node(New Save)[m;src;hd;dest;o]]).
Definition ranked {A:Set} m src hd p dest(o:term label A):task A:=(dest,node(New RankOnly)[m;src;hd;p;o]).
Definition borrow {A:Set} k m src hd p x y dest(o:term label A):task A:=(node(New(Borrow k))[m;src;hd;p;x;y;dest],o).
Definition next {A:Set} k m src hd p x y dest(o:term label A):task A:=match k with RadixRAMSource.Absent|RadixRAMSource.ZeroRank|RadixRAMSource.Component=>discard x(discard y(ranked m src hd p dest o))|_=>borrow k m src hd p x y dest o end.
Definition check {A:Set} m src hd p t(o:term label A):=equation p(node(Old(RadixRAMRankAnswer.elib(RadixRAMRankEval.row Rows.Copy)))[node(Old(RadixRAMRankAnswer.elib(RadixRAMRankEval.New RadixRAMRankEval.Save)))[m;src;hd;node(Old(RadixRAMRankAnswer.New RadixRAMRankAnswer.WantRaw))[t;o]]]).
Definition result {A:Set} b m src hd(o:term label A):task A:=(node(Old(RadixRAMRankAnswer.New(RadixRAMRankAnswer.Result b)))[m;src;hd],o).
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |Save,Old(RadixRAMRankAnswer.Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))))))))))))))))=>Some(equation(v 3)(node(gate RadixRAMTrie.Read)[v 0;node(New Reply)[v 2;v 4;v 1;v 5;v 6]]))
 |Reply,Old(RadixRAMRankAnswer.Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))))))))))))))))))))))))))))))=>Some(equation(v 1)(node(New Record)[v 2;v 0;v 3;v 4;v 5;v 6]))
 |Record,Old(RadixRAMRankAnswer.Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))))))))))))))))))))))))))))))=>Some(act(next(RadixRAMSourceBank.decode s)(v 2)(v 3)(v 4)(v 5)(v 0)(v 1)(v 6)(v 7)))
 |Resume,Old(RadixRAMRankAnswer.Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))))))))))))))))=>Some(equation(v 0)(v 1))
 |RankOnly,New Raw=>Some(check(v 1)(v 2)(v 3)(v 4)(v 0)(v 5))
 |RankOnly,New Virtual=>Some(act(discard(v 5)(discard(v 0)(discard(v 1)(result false(v 2)(v 3)(v 4)(v 6))))))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMRankAnswer.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMRankAnswer.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;try reflexivity;repeat match goal with
 |x:RadixRAMRankAnswer.label|-_=>destruct x;try reflexivity|x:RadixRAMRequests.label|-_=>destruct x;try reflexivity|x:RadixRAMSpine.label|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.label|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.label|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.label|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.label|-_=>destruct x;try reflexivity|x:RadixRAMHeads.label|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.label|-_=>destruct x;try reflexivity|x:RadixRAMSource.label|-_=>destruct x;try reflexivity|x:RadixRAMStatements.label|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.label|-_=>destruct x;try reflexivity|x:RadixRAMEvents.label|-_=>destruct x;try reflexivity|x:RadixRAMProof.label|-_=>destruct x;try reflexivity|x:RadixRAMBindings.label|-_=>destruct x;try reflexivity|x:RadixRAMCast.label|-_=>destruct x;try reflexivity|x:RadixRAMMark.label|-_=>destruct x;try reflexivity|x:RadixRAMBranch.label|-_=>destruct x;try reflexivity|x:RadixRAMContract.label|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.label|-_=>destruct x;try reflexivity|x:RadixRAMPrefix.label|-_=>destruct x;try reflexivity|x:RadixRAMToken.label|-_=>destruct x;try reflexivity|x:RadixRAMIndex.label|-_=>destruct x;try reflexivity|x:RadixRAMCursor.label|-_=>destruct x;try reflexivity
 |x:RadixRAMArithmetic.label|-_=>destruct x;try reflexivity|x:RadixRAMPaths.label|-_=>destruct x;try reflexivity|x:RadixRAMLiteral.label|-_=>destruct x;try reflexivity|x:RadixRAMLocal.label|-_=>destruct x;try reflexivity|x:RadixRAMChild.label|-_=>destruct x;try reflexivity
 |x:RadixRAMBuild.label|-_=>destruct x;try reflexivity|x:RadixRAMTrie.label|-_=>destruct x;try reflexivity|x:I.label|-_=>destruct x;try reflexivity|x:X.label|-_=>destruct x;try reflexivity|x:B.label|-_=>destruct x;try reflexivity|x:T.label|-_=>destruct x;try reflexivity
 |x:S.label|-_=>destruct x;try reflexivity|x:S.F.label|-_=>destruct x;try reflexivity|x:Bits.label|-_=>destruct x;try reflexivity|x:Rows.label|-_=>destruct x;try reflexivity|x:Rows.local|-_=>destruct x;try reflexivity
 |x:B.control|-_=>destruct x;try reflexivity|x:RadixRAMToken.control|-_=>destruct x;try reflexivity|x:RadixRAMRankAnswer.control|-_=>destruct x;try reflexivity|x:RadixRAMRequests.control|-_=>destruct x;try reflexivity|x:RadixRAMSpine.control|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.control|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.control|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.control|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.control|-_=>destruct x;try reflexivity|x:RadixRAMHeads.control|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.control|-_=>destruct x;try reflexivity|x:RadixRAMSource.control|-_=>destruct x;try reflexivity|x:RadixRAMStatements.control|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.control|-_=>destruct x;try reflexivity|x:RadixRAMEvents.control|-_=>destruct x;try reflexivity|x:RadixRAMBindings.control|-_=>destruct x;try reflexivity|x:RadixRAMProof.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.control|-_=>destruct x;try reflexivity|x:RadixRAMTrie.control|-_=>destruct x;try reflexivity|x:RadixRAMArithmetic.control|-_=>destruct x;try reflexivity|x:Bits.op|-_=>destruct x;try reflexivity|x:RadixRAMBranch.control|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.control|-_=>destruct x;try reflexivity|x:RadixRAMCursor.control|-_=>destruct x;try reflexivity|x:RadixRAMChild.control|-_=>destruct x;try reflexivity|x:RadixRAMBuild.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.kind|-_=>destruct x;try reflexivity|x:RadixRAMRequests.count|-_=>destruct x;try reflexivity|x:RadixRAMRequests.guard|-_=>destruct x;try reflexivity|x:control|-_=>destruct x;try reflexivity end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:RadixRAMProof.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:RadixRAMHeads.kind|-_=>destruct k|x:R.symbol|-_=>destruct x;try reflexivity|k:Datatypes.comparison|-_=>destruct k|x:RadixRAMSource.template|-_=>destruct x;try reflexivity|x:ClosedTarget.op|-_=>destruct x;try reflexivity end;try reflexivity;unfold tested;cbn[fresh_rules];match goal with x:R.small|-_=>destruct(RadixRAMSourceBank.decode x)end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMRankAnswer.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMRankAnswer.pos pos RadixRAMRankAnswer.aux aux RadixRAMRankAnswer.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMRankAnswer.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Definition controls:=[Save;Reply;Record;RankOnly;Resume;Raw;Virtual]++map Borrow RadixRAMSource.descriptors.
Definition labels:=map Old RadixRAMRankAnswer.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMRankAnswer.finite_signature|right;apply in_map];destruct c;try destruct k;cbn;tauto. Qed.
Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(RadixRAMBindings.table x y).
Proof. unfold bnd;rewrite inherited,RadixRAMRankAnswer.bnd_rules;destruct(RadixRAMBindings.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Local Ltac word_proof k:=unfold word,RadixRAMRankAnswer.word,RadixRAMRequests.word,RadixRAMSpine.word,RadixRAMBindings.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma bnd_word {A B0:Set} k(f:A->term label B0):sub_term f(rename bnd(@RadixRAMBindings.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_lift {A:Set} k:rename bnd(@RadixRAMBindings.word A k)=word k. Proof. word_proof k. Qed.
Lemma val_view {A:Set} s x y:@val A(Some(s,x,y))=node(gate(RadixRAMTrie.Value s))[word x;word y].
Proof. unfold val;change(rename bnd(@node RadixRAMBindings.label A(RadixRAMBindings.gate(RadixRAMTrie.Value s))[RadixRAMBindings.word x;RadixRAMBindings.word y])=node(gate(RadixRAMTrie.Value s))[word x;word y]);cbn[rename map];now rewrite !bnd_lift. Qed.
Lemma bnd_val {A B0:Set} x(f:A->term label B0):sub_term f(rename bnd(@RadixRAMBindings.val A x))=val x.
Proof. destruct x as[[[s a]e]|];[change(sub_term f(rename bnd(node(RadixRAMBindings.gate(RadixRAMTrie.Value s))[RadixRAMBindings.word a;RadixRAMBindings.word e]))=val(Some(s,a,e)));cbn[rename sub_term map];now rewrite !bnd_word,val_view|reflexivity]. Qed.
Definition bstore {A:Set} t:=rename bnd(@RadixRAMBindings.store A t).
Lemma bnd_store {A B0:Set} t(f:A->term label B0):sub_term f(rename bnd(@RadixRAMBindings.store A t))=store t.
Proof. replace (store t)with(@bstore B0 t)by(unfold bstore,store,RadixRAMRankAnswer.store,RadixRAMRequests.store,RadixRAMSpine.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store,RadixRAMBindings.store;rewrite !rename_twice;reflexivity).
 unfold bstore;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename bnd(node(RadixRAMBindings.gate RadixRAMTrie.Tip)[RadixRAMBindings.val(Some(s,a,e))]))=node(gate RadixRAMTrie.Tip)[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite bnd_val.
 - change(sub_term f(rename bnd(node(RadixRAMBindings.gate RadixRAMTrie.Pair)[RadixRAMBindings.store l;RadixRAMBindings.store r]))=node(gate RadixRAMTrie.Pair)[rename bnd(RadixRAMBindings.store l);rename bnd(RadixRAMBindings.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.
Lemma copy {A:Set} p(o:term label A):W.path pos table(equation(word p)(node(bnd(RadixRAMBindings.row Rows.Copy))[o]))(1+2*length p)(1+2*length p)(equation(node(bnd(RadixRAMBindings.row Rows.Copied))[word p;word p])o).
Proof. pose proof(@RadixRAMBindings.copy unit p(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)RadixRAMBindings.pos pos RadixRAMBindings.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !bnd_word in G. Qed.
Lemma dispose {A:Set} p(z:task A):W.path pos table(act(discard(word p)z))(2+length p)(2+length p)(act z).
Proof. destruct z as[x y];pose proof(@RadixRAMBindings.erase unit p(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Resume)[x;y])RadixRAMBindings.pos pos RadixRAMBindings.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite bnd_word in G;replace(2+length p)with((1+length p)+1)by lia;eapply W.link;[exact G|apply W.one,W.firing;reflexivity]. Qed.
Lemma packet {A:Set} s x y m src hd p d(o:term label A):W.path pos table(equation(node(gate(RadixRAMTrie.Value s))[x;y])(node(New Record)[m;src;hd;p;d;o]))1 1(act(next(RadixRAMSourceBank.decode s)m src hd p x y d o)).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(gate(RadixRAMTrie.Value s))[x;y])[x;y;m;src;hd;p;d;o])(act(next(RadixRAMSourceBank.decode s)(var 2)(var 3)(var 4)(var 5)(var 0)(var 1)(var 6)(var 7))))=Some(act(next(RadixRAMSourceBank.decode s)m src hd p x y d o)));destruct(RadixRAMSourceBank.decode s);reflexivity. Qed.
Definition simple k:=match k with RadixRAMSource.Absent|RadixRAMSource.ZeroRank|RadixRAMSource.Component=>true|_=>false end.
Definition request {A:Set} g m src hd p d(o:term label A):=if simple(RadixRAMSource.shape g)then act(ranked m src hd(word p)d o)else act(borrow(RadixRAMSource.shape g)m src hd(word p)(word(RadixRAMSource.first g))(word(RadixRAMSource.second g))d o).
Theorem resolve_site {A:Set} w f db m hd p d(o:term label A):RadixRAMSourceBank.represents w f db->length p=w->RadixRAMSourceBank.occupied p db->
 exists g n,W.path pos table(resolve m(store db)hd(word p)d o)n n(request g m(store db)hd p d o)/\
 RadixRAMSource.width w g/\RadixRAMSource.read_desc(number p)g=f(number p)/\n<=11*w+16.
Proof.
 intros M W[[[s a]e]Atp];destruct(@RadixRAMBindings.read unit p db(var tt)ltac:(rewrite W;exact(RadixRAMSourceBank.shape_of M)))as[i[Trace Cost]];rewrite Atp in Trace,Cost;pose proof(RadixRAMSourceBank.reads M p W Atp)as[Width Law].
 pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Reply)[m;hd;word p;d;o])RadixRAMBindings.pos pos RadixRAMBindings.table table(fun _=>eq_refl)bnd_rules _ _ _ _ Trace)as G;
 cbn[RadixRAMBindings.fetch graft place rename sub_graph sub_term map]in G;rewrite bnd_store,bnd_word,bnd_val,val_view in G;set(g:=RadixRAMSourceBank.unpack(s,a,e));fold g in Width,Law.
 assert(Final:exists n,W.path pos table(act(next(RadixRAMSourceBank.decode s)m(store db)hd(word p)(word a)(word e)d o))n n(request g m(store db)hd p d o)/\n<=2*w+4).
 { destruct(RadixRAMSource.width_bounds Width)as[Wa We];change(length a<=w)in Wa;change(length e<=w)in We;unfold request,g,RadixRAMSourceBank.unpack;cbn[RadixRAMSource.shape RadixRAMSource.first RadixRAMSource.second];destruct(RadixRAMSourceBank.decode s);cbn[simple next];
 try solve[exists 0;split;[apply W.idle|lia]].
 all:exists((2+length a)+(2+length e));split;[eapply W.link;[apply dispose|apply dispose]|lia]. }
 destruct Final as[n[Done0 C]];exists g,((1+2*length p)+(1+(i+(1+(1+n)))));split.
 - eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply packet|exact Done0].
 - split;[exact Width|split;[exact Law|pose proof(RadixRAMSource.width_bounds Width)as H0;change(length a<=w/\length e<=w)in H0;cbn[entry_fee]in Cost;lia]]. Qed.
Lemma raw_test {A:Set} m src hd p t(o:term label A):W.path pos table(act(ranked m src hd p(node(New Raw)[t])o))1 1(check m src hd p t o).
Proof. apply W.one,W.firing;reflexivity. Qed.
Lemma virtual_test {A:Set} m src hd p l r(o:term label A):W.path pos table(act(ranked m src hd(word p)(target(product l r))o))
 (1+((2+length p)+((2+length l)+(2+length r))))(1+((2+length p)+((2+length l)+(2+length r))))(act(result false m src hd o)).
Proof. eapply W.link with(h:=act(discard(word p)(discard(word l)(discard(word r)(result false m src hd o)))));[apply W.one,W.firing;reflexivity|];eapply W.link;[apply dispose|];eapply W.link;[apply dispose|apply dispose]. Qed.
Print Assumptions resolve_site.
Print Assumptions virtual_test.
Print Assumptions signature.
Print Assumptions finite_signature.
