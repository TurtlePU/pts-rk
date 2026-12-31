From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec RecordRequests CompactRecords RAMPlacement RAMLayout NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative Intervals Streaming CompactRecords.
From PTSrk.ExplicitPTS.research Require RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Inductive control:Set:=Seed|BodyDepth|NextArg|ArgDepth|NextTarget|TargetDepth|Compare|Finish|Erase|Depth|Tail
 |Released|More|Last(b:bool)|Out(b:bool)|Checked(b:bool).
Inductive label:Set:=Old(s:RadixRAMSubstitute.label)|New(c:control).
Definition cur s:=Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.cur s))).
Definition src s:=cur(RadixRAMCursor.paths(RadixRAMPaths.Old(RadixRAMLiteral.core(RadixRAMChild.Old s)))).
Definition cg c:=cur(RadixRAMCursor.New c).
Definition row c:=Old(RadixRAMSubstitute.row c).
Definition drop c:=Old(RadixRAMSubstitute.drop c).
Definition base c:=src(RadixRAMBuild.New c).
Definition pos k:=match k with Old s=>RadixRAMSubstitute.pos s|New Released|New(Checked _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMSubstitute.aux s|New Released=>0|New Erase|New Tail|New(Checked _)=>1
 |New Depth|New More|New(Out _)|New Finish=>2|New(Last _)=>3|New Seed|New NextArg|New NextTarget|New Compare=>4
 |New BodyDepth|New ArgDepth|New TargetDepth=>5 end.
Definition word {A:Set} k:=rename Old(@RadixRAMSubstitute.word A k).
Definition store {A:Set} t:=rename cur(@RadixRAMCursor.store A t).
Fixpoint entries {A:Set}(xs:list I.entry):term label A:=match xs with []=>node(cg RadixRAMCursor.ListEnd)[]|((s,a),d)::ys=>node(cg(RadixRAMCursor.ListCons s))[word a;word d;entries ys]end.
Definition scan {A:Set} m p d(o:term label A):=equation(node(cg RadixRAMCursor.Task)[p;d;node(cg RadixRAMCursor.Empty)[]])(node(cg RadixRAMCursor.Next)[m;node(cg RadixRAMCursor.Drain)[o]]).
Definition run {A:Set} m b v t(o:term label A):=equation b(node(base RadixRAMBuild.Zero)[node(New Seed)[m;v;t;o]]).
Definition strip {A:Set} xs(o:term label A):=equation xs(node(New Erase)[o]).
Definition out {A:Set} b m(o:term label A):=equation(node(New(Checked b))[m])o.
Definition body {A:Set} l a r j(o:term label A):=equation l(node(Old(RadixRAMSubstitute.New RadixRAMSubstitute.Take))[a;r;j;node(Old(RadixRAMSubstitute.New RadixRAMSubstitute.Expect))[o]]).
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Seed,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.New RadixRAMBuild.Zeroed)))))))))))=>Some(equation (v 1)(node(row Rows.Copy)[node(New BodyDepth)[(v 2);(v 0);(v 3);(v 4);(v 5)]]))
 |BodyDepth,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))=>Some(scan (v 2) (v 3) (v 0)(node(New NextArg)[(v 4);(v 5);(v 1);(v 6)]))
 |NextArg,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.Collected)))))=>Some(equation (v 4)(node(row Rows.Copy)[node(New ArgDepth)[(v 0);(v 2);(v 1);(v 3);(v 5)]]))
 |ArgDepth,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))=>Some(scan (v 2) (v 3) (v 0)(node(New NextTarget)[(v 4);(v 5);(v 1);(v 6)]))
 |NextTarget,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.Collected)))))=>Some(equation (v 4)(node(row Rows.Copy)[node(New TargetDepth)[(v 0);(v 3);(v 2);(v 1);(v 5)]]))
 |TargetDepth,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))=>Some(scan (v 2) (v 3) (v 0)(node(New Compare)[(v 4);(v 5);(v 1);(v 6)]))
 |Compare,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.Collected)))))=>Some(body (v 2) (v 3) (v 1) (v 4)(node(New Finish)[(v 0);(v 5)]))
 |Finish,Old(RadixRAMSubstitute.New(RadixRAMSubstitute.Verdict b))=>Some(strip (v 0)(node(New More)[(v 1);node(New More)[(v 2);node(New(Last b))[(v 3);(v 4);(v 5)]]]))
 |Erase,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.ListEnd)))))=>Some(equation(node(New Released)[])(v 0))
 |Erase,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New(RadixRAMCursor.ListCons _))))))=>Some(equation (v 0)(node(drop RadixRAMChild.Discard)[node(New Depth)[(v 1);node(New Tail)[node(New More)[(v 2);(v 3)]]]]))
 |Depth,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))=>Some(equation (v 0)(node(drop RadixRAMChild.Discard)[(v 1)]))
 |Tail,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))=>Some(equation(node(New Released)[])(v 0))
 |More,New Released=>Some(strip (v 0) (v 1))
 |Last b,New Released=>Some(equation (v 0)(node(drop RadixRAMChild.Discard)[node(New(Out b))[(v 1);(v 2)]]))
 |Out b,Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))=>Some(out b (v 0) (v 1))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMSubstitute.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMSubstitute.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMSubstitute.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMSubstitute.pos pos RadixRAMSubstitute.aux aux RadixRAMSubstitute.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMSubstitute.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.

Lemma cur_rules x y:table(cur x)(cur y)=option_map(place cur)(RadixRAMCursor.table x y).
Proof. unfold cur;rewrite inherited,RadixRAMSubstitute.inherited,RadixRAMPrefix.inherited,RadixRAMToken.cur_rules;destruct(RadixRAMCursor.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma src_rules x y:table(src x)(src y)=option_map(place src)(RadixRAMBuild.table x y).
Proof. unfold src;rewrite cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited,RadixRAMLiteral.child_rules,RadixRAMChild.inherited;destruct(RadixRAMBuild.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k := unfold word,RadixRAMSubstitute.word,RadixRAMPrefix.word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;let IH:=fresh in induction k as[|a k IH];cbn [stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMSubstitute.word A k))=word k. Proof. word_proof k. Qed.
Lemma cur_word {A D:Set} k(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.word A k))=word k. Proof. word_proof k. Qed.
Lemma src_word {A D:Set} k(f:A->term label D):sub_term f(rename src(@RadixRAMBuild.word A k))=word k. Proof. word_proof k. Qed.
Lemma lift_cur_word {A:Set} k:rename cur(@RadixRAMCursor.word A k)=word k. Proof. word_proof k. Qed.
Lemma cur_value {A D:Set} r(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.val A r))=rename cur(@RadixRAMCursor.val D r).
Proof. destruct r as[[[s a]e]|];[rewrite !RadixRAMCursor.val_view;cbn[rename sub_term map];now rewrite !cur_word,!lift_cur_word|reflexivity]. Qed.
Lemma cur_store {A D:Set} t(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite cur_value.
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.
Lemma sub_entries {A D:Set} xs(f:A->term label D):sub_term f(rename Old(@RadixRAMSubstitute.entries A xs))=entries xs.
Proof. induction xs as[|[[s a]d]xs IH];[reflexivity|cbn[RadixRAMSubstitute.entries rename sub_term map];now rewrite !sub_word,IH]. Qed.
Lemma cur_entries {A D:Set} xs(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.entries A xs))=entries xs.
Proof. induction xs as[|[[s a]d]xs IH];[reflexivity|cbn[RadixRAMCursor.entries rename sub_term map];now rewrite !cur_word,IH]. Qed.
Lemma zeros {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(base RadixRAMBuild.Zero)[o]))(1+2*length k)(1+2*length k)
 (equation(node(base RadixRAMBuild.Zeroed)[word k;word(repeat false(length k))])o).
Proof. pose proof(@RadixRAMBuild.zeros unit k(var tt))as P;pose proof(@W.transferred _ _ _ _ src(fun _:unit=>o)RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)src_rules _ _ _ _ P)as Run.
 cbn[RadixRAMBuild.zeroed graft place rename sub_graph sub_term map]in Run;now rewrite !src_word in Run. Qed.
Local Ltac from_cur o P := let G:=fresh "G" in pose proof(@W.transferred _ _ _ _ cur(fun _:unit=>o)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)cur_rules _ _ _ _ P)as G;
 cbn[RadixRAMCursor.next RadixRAMCursor.stack RadixRAMCursor.collected graft place rename sub_graph sub_term map]in G;rewrite ?cur_word,?cur_store,?cur_entries in G;exact G.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMCursor.copy unit k(var tt))as P;from_cur o P. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(drop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMCursor.erase unit k(var tt))as P;from_cur o P. Qed.
Lemma length_annotated x:forall k,length(Streaming.annotate k x)=nodes(raw_node x).
Proof. induction x;intros;cbn[Streaming.annotate length raw_node nodes];try reflexivity;destruct o;cbn[raw_node nodes];now rewrite length_app,IHx1,IHx2. Qed.
Definition zero w:=repeat false w.
Lemma from_directory {A:Set} w rs t p x(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->placed(map I.decoded rs)(number p)(raw_node x)->
 exists ys n,W.path pos table(scan(store t)(word p)(word(zero w))o)n n(equation(node(cg RadixRAMCursor.Collected)[store t;entries ys])o)/\
 map RadixRAMCursor.observe ys=Streaming.annotate 0 x/\Forall(I.uniform w)ys/\length ys=nodes(raw_node x)/\n<=(nodes(raw_node x)+1)*(36*w+58).
Proof. intros M U Size L Px;pose proof(@located_size _ _ _ Px)as Sx;rewrite length_map in Sx.
 destruct(@RadixRAMCursor.raw_annotated unit w rs t p(zero w)x(var tt) M U Size L(repeat_length _ _) Px ltac:(unfold zero;rewrite RadixRAMBuild.initial_zero;lia))as[ys[n[P[Law[F C]]]]].
 exists ys,n;split;[from_cur o P|];unfold zero in Law;rewrite RadixRAMBuild.initial_zero in Law;repeat split;auto.
 apply(f_equal(@length _))in Law;now rewrite length_map,length_annotated in Law. Qed.
Lemma compare_buffer {A:Set} w xs arg ys b v t(o:term label A):
 Forall(I.uniform w)xs->Forall(I.uniform w)arg->Forall(I.uniform w)ys->
 map RadixRAMCursor.observe xs=Streaming.annotate 0 b->map RadixRAMCursor.observe arg=Streaming.annotate 0 v->map RadixRAMCursor.observe ys=Streaming.annotate 0 t->
 exists y z n,W.path pos table(body(entries xs)(entries arg)(entries ys)(word(zero w))o)n n(equation(node(Old(RadixRAMSubstitute.New(RadixRAMSubstitute.Verdict y)))[entries xs;entries arg;entries z;word(zero w)])o)/\
 (y=true<->ClosedTarget.substitute 0 v b=t)/\Forall(I.uniform w)z/\length z<=length ys/\n<=(length xs+length ys+1)*(38*w+68).
Proof. intros X V Y S1 S2 S3;destruct(@RadixRAMSubstitute.contracted_buffer unit w xs arg ys(zero w)b v t(var tt) X V Y(repeat_length _ _)S1 S2 S3)as[y[z[n[P C]]]];exists y,z,n;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMSubstitute.pos pos RadixRAMSubstitute.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G;
 cbn[RadixRAMSubstitute.run RadixRAMSubstitute.verdict graft place rename sub_graph sub_term map]in G;now rewrite !sub_entries,!sub_word in G. Qed.
Lemma reclaim {A:Set} w xs:Forall(I.uniform w)xs->forall o:term label A,exists n,
 W.path pos table(strip(entries xs)o)n n(equation(node(New Released)[])o)/\n<=length xs*(2*w+6)+1.
Proof. induction 1 as[|[[s a]d]xs [La Ld] All IH];intro o.
 - exists 1;split;[apply W.one,W.firing;reflexivity|cbn;lia].
 - cbn[fst snd]in La,Ld;destruct(IH o)as[f[P C]];exists(1+((1+length a)+(1+((1+length d)+(1+(1+f))))));split;[|cbn[length];nia].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|].
   eapply W.link;[apply erase|];do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);exact P. Qed.
Lemma cleanup {A:Set} w b l a r j(m o:term label A):Forall(I.uniform w)l->Forall(I.uniform w)a->Forall(I.uniform w)r->length j=w->
 exists n,W.path pos table(equation(node(Old(RadixRAMSubstitute.New(RadixRAMSubstitute.Verdict b)))[entries l;entries a;entries r;word j])(node(New Finish)[m;o]))
 n n(out b m o)/\n<=(length l+length a+length r)*(2*w+6)+w+9.
Proof. intros L V R J;set(ending:=node(New(Last b))[word j;m;o]);set(after_arg:=node(New More)[entries r;ending]);set(after_body:=node(New More)[entries a;after_arg]).
 destruct(@reclaim A w l L after_body)as[x[P D]];destruct(@reclaim A w a V after_arg)as[y[Q E]];destruct(@reclaim A w r R ending)as[z[S0 F]].
 exists(1+(x+(1+(y+(1+(z+(1+((1+length j)+1))))))));split;[|nia].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact S0|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]. Qed.
Theorem raw_contraction {A:Set} w rs t p q k b v x(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->length k=w->
 placed(map I.decoded rs)(number p)(raw_node b)->placed(map I.decoded rs)(number q)(raw_node v)->placed(map I.decoded rs)(number k)(raw_node x)->
 exists y n,W.path pos table(run(store t)(word p)(word q)(word k)o)n n(out y(store t)o)/\
 (y=true<->ClosedTarget.substitute 0 v b=x)/\n<=(nodes(raw_node b)+nodes(raw_node v)+nodes(raw_node x)+4)*(90*w+165).
Proof.
 intros M U Size Lp Lq Lk Pb Pv Px;set(z:=word(zero w):term label A).
 destruct(@from_directory A w rs t p b(node(New NextArg)[word q;word k;z;o])M U Size Lp Pb)as[bs[nb[B[Btext[Ub[Bl Bn]]]]]].
 destruct(@from_directory A w rs t q v(node(New NextTarget)[entries bs;word k;z;o])M U Size Lq Pv)as[vs[nv[V[Vtext[Uv[Vl Vn]]]]]].
 destruct(@from_directory A w rs t k x(node(New Compare)[entries bs;entries vs;z;o])M U Size Lk Px)as[xs[nx[X[Xtext[Ux[Xl Xn]]]]]].
 destruct(@compare_buffer A w bs vs xs b v x(node(New Finish)[store t;o]) Ub Uv Ux Btext Vtext Xtext)as[y[r[nc[C[Law[Ur[RL Cn]]]]]]].
 destruct(@cleanup A w y bs vs r(zero w)(store t)o Ub Uv Ur(repeat_length _ _))as[h[H Hn]].
 assert(Lz:length(zero w)=w)by apply repeat_length.
 exists y,((1+2*length p)+(1+((1+2*length(zero w))+(1+(nb+(1+((1+2*length(zero w))+(1+(nv+(1+((1+2*length(zero w))+(1+(nx+(1+(nc+h)))))))))))))));split;[|split;[exact Law|]].
 2:{ rewrite Lp,Lz;rewrite Bl,Vl in Hn;rewrite Bl,Xl in Cn;rewrite Xl in RL.
     assert(RC:(nodes(raw_node b)+nodes(raw_node v)+length r)*(2*w+6)<=(nodes(raw_node b)+nodes(raw_node v)+nodes(raw_node x))*(2*w+6))by(apply Nat.mul_le_mono_r;lia).
     clear -Bn Vn Xn Cn Hn RC;lia. }
 unfold run;eapply W.link;[apply zeros|];rewrite Lp.
 do 2(eapply W.link;[first[apply W.one,W.firing;reflexivity|apply copy]|]);eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact B|].
 do 2(eapply W.link;[first[apply W.one,W.firing;reflexivity|apply copy]|]);eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact V|].
 do 2(eapply W.link;[first[apply W.one,W.firing;reflexivity|apply copy]|]);eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact X|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact C|exact H]. Qed.
Definition controls:=[Seed;BodyDepth;NextArg;ArgDepth;NextTarget;TargetDepth;Compare;Finish;Erase;Depth;Tail;Released;More;Last false;Last true;Out false;Out true;Checked false;Checked true].
Definition labels:=map Old RadixRAMSubstitute.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMSubstitute.finite_signature|right;apply in_map];destruct c;try destruct b;cbn;tauto. Qed.
Print Assumptions raw_contraction.
Print Assumptions signature.
Print Assumptions finite_signature.
