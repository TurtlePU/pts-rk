From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope RAMDeclarations.
From PTSrk.ExplicitPTS.research Require RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Q:=RadixRAMScopeRun. Module Ev:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings.
Inductive control:Set:=Open|Head|Keep|Initialized|Select|Receive|Reject|Found|Missing.
Inductive label:Set:=Old(s:Q.label)|New(c:control).
Definition child_l s:=Old(Q.bnd(Bnd.cur(RadixRAMCursor.paths(RadixRAMPaths.Old(RadixRAMLiteral.core s))))).
Definition ar s:=Old(Q.bnd(Bnd.ar s)).
Definition alu c:=ar(RadixRAMArithmetic.New c).
Definition hop c:=child_l(RadixRAMChild.New c).
Definition row c:=Old(Q.row c).
Definition word {A:Set} x:=rename Old(@Q.word A x).
Definition store {A:Set} x:=rename Old(@Q.store A x).
Definition facts {A:Set} xs:=rename Old(@Q.facts A xs).
Definition pos k:=match k with Old s=>Q.pos s|New Initialized|New Found|New Missing=>true|_=>false end.
Definition aux k:=match k with Old s=>Q.aux s|New Open=>1|New Select=>2|New Receive|New Missing=>3|New Head|New Found|New Reject=>4|New Initialized=>5|New Keep=>6 end.
Definition start {A:Set} m p(o:term label A):=equation p(node(Old(Q.src(RadixRAMBuild.New RadixRAMBuild.Zero)))[node(Old(Q.New Q.Prepare))[m;node(New Open)[o]]]).
Definition initialized {A:Set} m env h fs count(o:term label A):=equation(node(New Initialized)[m;env;h;fs;count])o.
Definition choose {A:Set} m c j(o:term label A):=equation c(node(alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus true Eq))[j;node(New Select)[m;o]]).
Definition state {A:Set} m p(o:term label A):=equation(node(hop RadixRAMChild.State)[m;p])o.
Definition endtwice {A:Set}(o:term label A):=node(hop(RadixRAMChild.Do RadixRAMChild.Successor))[node(hop(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[node(hop(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[o]]].
Definition found {A:Set} m c id p(o:term label A):=equation(node(New Found)[m;c;id;p])o.
Definition missing {A:Set} m c id(o:term label A):=equation(node(New Missing)[m;c;id])o.
Definition decide {A:Set} ord m d c id(o:term label A):=match ord with Gt=>state m d(endtwice(node(New Receive)[c;id;o]))
 | _=>equation d(node(hop RadixRAMChild.Discard)[node(New Reject)[m;c;id;o]]) end.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Open,Old(Q.New Q.Resolved)=>Some(equation(v 3)(node(New Head)[v 0;v 1;v 2;v 4]))
 |Head,Old(Q.New(Q.FPlain P.Other))=>Some(equation(v 0)(node(row Rows.Copy)[node(New Keep)[v 1;v 2;v 3;v 4;v 5;v 6]]))
 |Keep,Old(Q.Old(Ev.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))))))))))=>Some(initialized(v 4)(v 5)(v 6)(node(Old(Q.New(Q.FPlain P.Other)))[v 0;v 2;v 3])(v 1)(v 7))
 |Select,Old(Q.Old(Ev.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned carry ord)))))))))))))))=>Some(decide ord(v 3)(v 0)(v 1)(v 2)(v 4))
 |Receive,Old(Q.Old(Ev.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.State))))))))))))))))))=>Some(found(v 0)(v 2)(v 3)(v 1)(v 4))
 |Reject,Old(Q.Old(Ev.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))))))=>Some(missing(v 0)(v 1)(v 2)(v 3))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(Q.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(Q.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:Q.label|-_=>destruct x|x:Ev.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:Q.control|-_=>destruct x|x:Ev.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|k:Datatypes.comparison|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(Q.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old Q.pos pos Q.aux aux Q.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)Q.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma ar_rules x y:table(ar x)(ar y)=option_map(place ar)(RadixRAMArithmetic.table x y).
Proof. unfold ar;rewrite inherited,Q.bnd_rules,Bnd.ar_rules;destruct(RadixRAMArithmetic.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma child_rules x y:table(child_l x)(child_l y)=option_map(place child_l)(RadixRAMChild.table x y).
Proof. unfold child_l;rewrite inherited,Q.bnd_rules,Bnd.cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited,RadixRAMLiteral.child_rules;
 destruct(RadixRAMChild.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,Q.word,Bnd.word,RadixRAMArithmetic.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma q_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@Q.word A k))=word k. Proof. word_proof k. Qed.
Lemma ar_word {A D:Set} k(f:A->term label D):sub_term f(rename ar(@RadixRAMArithmetic.word A k))=word k. Proof. word_proof k. Qed.
Lemma child_word {A D:Set} k(f:A->term label D):sub_term f(rename child_l(@RadixRAMChild.word A k))=word k. Proof. word_proof k. Qed.
Definition val {A:Set} r:=rename Old(rename Q.bnd(@Bnd.val A r)).
Lemma q_value {A D:Set} x(f:A->term label D):sub_term f(rename Old(rename Q.bnd(@Bnd.val A x)))=val x.
Proof. destruct x as[[[s a]e]|];[unfold val;change(sub_term f(rename Old(node(Q.bnd(Bnd.gate(RadixRAMTrie.Value s)))[Q.word a;Q.word e]))=rename Old(node(Q.bnd(Bnd.gate(RadixRAMTrie.Value s)))[Q.word a;Q.word e]));cbn[rename sub_term map];now rewrite !q_word|reflexivity]. Qed.
Lemma q_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@Q.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(Q.bnd(Bnd.gate RadixRAMTrie.Tip))[rename Q.bnd(Bnd.val(Some(s,a,e)))]))=
     rename Old(node(Q.bnd(Bnd.gate RadixRAMTrie.Tip))[rename Q.bnd(Bnd.val(Some(s,a,e)))]));cbn[rename sub_term map];now rewrite q_value.
 - change(sub_term f(rename Old(node(Q.bnd(Bnd.gate RadixRAMTrie.Pair))[Q.store l;Q.store r]))=rename Old(node(Q.bnd(Bnd.gate RadixRAMTrie.Pair))[Q.store l;Q.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.
Lemma child_store {A D:Set} t(f:A->term label D):sub_term f(rename child_l(@RadixRAMChild.store A t))=store t.
Proof. rewrite <-(@q_store A D t f);unfold Q.store,Bnd.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma q_facts {A D:Set} es(f:A->term label D):sub_term f(rename Old(@Q.facts A es))=facts es.
Proof. unfold facts;induction es as[|[k p a|p a d|p a d|p]es IH];cbn[Q.facts rename sub_term map];rewrite ?IH,?q_word;reflexivity. Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@Q.copy unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)Q.pos pos Q.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !q_word in G. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(hop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(hop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMChild.erase unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ child_l(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)child_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !child_word in G. Qed.
Lemma statement_field {A:Set} w rs t p(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->S(number p)<2^w->
 exists y n,W.path pos table(state(store t)(word p)(endtwice o))n n(state(store t)(word y)o)/\length y=w/\number y=child(map I.decoded rs)(number p)2/\n<=24*w+37.
Proof. intros M U P0 Size;destruct(@RadixRAMChild.child_address unit w rs t(number p)p 2(var tt)M U P0 eq_refl Size)as(y&n&Trace&W&Num&C).
 pose proof(@W.transferred _ _ _ _ child_l(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)child_rules _ _ _ _ Trace)as G;
 cbn[RadixRAMChild.state RadixRAMChild.at_child RadixRAMChild.jumps graft place rename sub_graph sub_term map]in G;rewrite !child_store,!child_word in G. exists y,n;split;[exact G|split;[exact W|split;[exact Num|lia]]]. Qed.
Lemma select_fire {A:Set} carry ord(m d c id o:term label A):W.path pos table(equation(node(alu(RadixRAMArithmetic.Returned carry ord))[d;c;id])(node(New Select)[m;o]))1 1(decide ord m d c id o).
Proof. apply W.one,W.firing;destruct ord;reflexivity. Qed.
Definition response {A:Set} m c id opt(o:term label A):=match opt with Some p=>found m c id(word p)o|None=>missing m c id o end.
Theorem declaration {A:Set} w rs t c id(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length c=w->length id=w->
 exists opt n,W.path pos table(choose(store t)(word c)(word id)o)n n(response(store t)(word c)(word id)opt o)/\
 (match opt with Some p=>length p=w/\number id<number c/\number p=statement_address(map I.decoded rs)0(number c)(number id)
 |None=>number c<=number id end)/\n<=27*w+41.
Proof.
 intros M U C Id;set(z:=RadixRAMArithmetic.arithmetic RadixRAMArithmetic.Minus c id true Eq);set(d:=RadixRAMArithmetic.digits z).
 pose proof(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Minus c id true Eq ltac:(lia))as[Width[Order Num]];fold z d in Width,Order,Num.
 assert(O:RadixRAMArithmetic.ordering z=(number c?=number id))by(rewrite Order;unfold RadixRAMArithmetic.terminal_order;destruct(number c?=number id);reflexivity).
 pose proof(@RadixRAMArithmetic.execute unit RadixRAMArithmetic.Minus c id true Eq(var tt)ltac:(lia))as P0.
 pose proof(@W.transferred _ _ _ _ ar(fun _:unit=>node(New Select)[store t;o])RadixRAMArithmetic.pos pos RadixRAMArithmetic.table table(fun _=>eq_refl)ar_rules _ _ _ _ P0)as G.
 cbn[RadixRAMArithmetic.start RadixRAMArithmetic.ret graft place rename sub_graph sub_term map]in G;rewrite !ar_word in G;fold z d in G;rewrite O in G.
 destruct(Nat.ltb_spec(number id)(number c))as[Valid|Invalid].
 - assert(K:(number c?=number id)=Gt)by(now apply Nat.compare_gt_iff);rewrite K in G;cbn[RadixRAMArithmetic.numerical Nat.b2n]in Num;fold d in Num.
   assert(D:number d=number c-S(number id))by(destruct(RadixRAMArithmetic.flags z);cbn[Nat.b2n]in Num;[pose proof(NetALU.word_range d)as L;rewrite Width in L;lia|lia]).
   assert(Sp:S(number d)<2^w)by(pose proof(NetALU.word_range c)as L;rewrite C in L;lia).
   destruct(@statement_field A w rs t d(node(New Receive)[word c;word id;o])M U ltac:(lia)Sp)as(y&i&Trace&Wy&Ny&Ic).
   exists(Some y),((3*length c+2)+(1+(i+1)));split;[eapply W.link;[exact G|];eapply W.link;[apply select_fire|];eapply W.link;[exact Trace|apply W.one,W.firing;reflexivity]|split;[split;[exact Wy|split;[exact Valid|rewrite Ny,D;reflexivity]]|lia]].
 - exists None,((3*length c+2)+(1+((1+length d)+1)));split;[|split;lia].
   eapply W.link;[exact G|];eapply W.link;[apply select_fire|];destruct(Nat.compare_spec(number c)(number id));try lia.
   all:eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]. Qed.
Lemma empty_position xs f:forall p,exists fs,RadixRAMScopeFacts.rows[](Ev.file_plan xs p f)=Q.Plain P.Other(p+entries f)0::fs.
Proof. induction f as[|f IH c T];intro p;cbn[Ev.file_plan RadixRAMScopeFacts.rows];[exists[];now rewrite Nat.add_0_r|].
 destruct(IH(child xs p 0))as[tail H];rewrite H;cbn[List.app];eexists;f_equal;change(Q.Plain P.Other(S p+entries f)0=Q.Plain P.Other(p+S(entries f))0);
 f_equal;lia. Qed.
Lemma first_fact xs f es:map Q.numeric es=Q.file_facts xs 0 f->
 exists p a rest,es=Q.Plain P.Other p a::rest/\number p=entries f.
Proof.
 intros Val;pose proof(@RadixRAMScopeFacts.annotate_events(Ev.file_plan xs 0 f)[][])as E0;rewrite app_nil_r in E0;cbn[Q.annotate]in E0;rewrite app_nil_r in E0;
 unfold Q.file_facts in Val;rewrite E0 in Val;cbn[snd]in Val;destruct(@empty_position xs f 0)as[tail H];rewrite H in Val;cbn[Nat.add]in Val.
 destruct es as[|[k p a| | |]rest];cbn[map Q.numeric]in Val;try discriminate;injection Val as T P0 _;subst k;exists p,a,rest;auto. Qed.
Theorem directory {A:Set} w rs t f p(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->number p=0->
 placed(map I.decoded rs)0(library_node f)->exists env h fs c n,W.path pos table(start(store t)(word p)o)n n(initialized(store t)(store env)(word h)(facts fs)(word c)o)/\
 Bnd.represents w [] env/\length h=w/\number h=0/\Forall(Q.width w)fs/\map Q.numeric fs=Q.file_facts(map I.decoded rs)0 f/\length c=w/\number c=entries f/\
 n<=(nodes(library_node f)+1)*(182*w+314).
Proof.
 intros M U Size Wp P0 X;destruct(@Q.resolved_file unit w rs t f p(var tt)M U Size Wp ltac:(now rewrite P0))as(env&h&fs&i&Trace&Safe&Wh&Nh&Ws&Val&Ic).
 rewrite P0 in Val;destruct(@first_fact _ _ _ Val)as(c&a&rest& ->&Count);pose proof(Forall_inv Ws)as Wc;destruct Wc as[Wc Wa].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New Open)[o])Q.pos pos Q.table table(fun _=>eq_refl)inherited _ _ _ _ Trace)as G;
 cbn[Q.start Q.resolved graft place rename sub_graph sub_term map]in G;rewrite !q_store,!q_word,q_facts in G.
 exists env,h,(Q.Plain P.Other c a::rest),c,(i+(1+(1+((1+2*length c)+1))));split.
 - eapply W.link;[exact G|];do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply copy|apply W.one,W.firing;reflexivity].
 - split;[exact Safe|split;[exact Wh|split;[exact Nh|split;[exact Ws|split;[exact Val|split;[exact Wc|split;[exact Count|nia]]]]]]]. Qed.
Definition controls:=[Open;Head;Keep;Initialized;Select;Receive;Reject;Found;Missing].
Definition labels:=map Old Q.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,Q.finite_signature|right;apply in_map];destruct c;cbn;tauto. Qed.
Print Assumptions declaration.
Print Assumptions directory.
Print Assumptions signature.
Print Assumptions finite_signature.
