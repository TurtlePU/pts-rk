From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout Intervals MarkedCursor BorrowedCursor RecordContents CompactMachine.
From PTSrk.ExplicitPTS.research Require RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Module Edges.
Import RadixRAMPaths.
Definition good w rs (j:triple):=let '(p,k,q):=j in length p=w/\length k=w/\length q=w/\
 placed(map I.decoded rs)(number p)(raw_node(raw_at rs p))/\placed(map I.decoded rs)(number q)(raw_node(raw_at rs q)).
Lemma good_job w rs p k q x y:length p=w->length k=w->length q=w->placed(map I.decoded rs)(number p)(raw_node x)->placed(map I.decoded rs)(number q)(raw_node y)->good w rs(p,k,q).
Proof. intros P K Q X Y;unfold good;rewrite (@raw_read rs p x X),(@raw_read rs q y Y);auto. Qed.
Lemma safe_walk {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 forall ys x k ls(o:term label A),Forall(good w rs)ls->length k=w->placed(map I.decoded rs)(number k)(raw_node x)->
 placed(map I.decoded rs)(ends(map I.decoded rs)(number k))(arrows_node ys)->
 exists q js d,W.path pos table(crawl(store t)(word k)(jobs ls)o)d d(ended(store t)(word q)(jobs js)o)/\
 length q=w/\placed(map I.decoded rs)(number q)(raw_node(last_term x ys))/\
 map(denoted rs)js=rev(logical x ys)++map(denoted rs)ls/\Forall(good w rs)js/\d<=(length ys+1)*(32*w+50).
Proof.
 intros M U Size ys;induction ys as[|[m y]ys IH];intros x k ls o Prior L P Ptr.
 all:set(h:=RadixRAMChild.end_word rs k);assert(Lh:length h=w)by(apply RadixRAMChild.end_width;auto);assert(H:number h=ends(map I.decoded rs)(number k))by(apply RadixRAMChild.end_exact);
 rewrite <-H in Ptr;destruct(@row_head w rs (number h) _ U Ptr)as[s[a[e[At[Tag[La E]]]]]];destruct(@locate A w rs t k(jobs ls)s a e o M U L At)as[d[S0 C0]];fold h in S0.
 - apply known_done in Tag;destruct(@end_job A w s a e(store t)h(word k)(jobs ls)o Tag La E Lh)as[f[Finish C]].
   exists k,ls,(d+f);split;[eapply W.link;eassumption|split;[exact L|split;[exact P|split;[reflexivity|split;[exact Prior|cbn[length Nat.add Nat.mul];lia]]]]].
 - apply known_step in Tag as[St Mark].
   pose proof(@located_child _ _ _ 0(raw_node y)Ptr eq_refl)as Py;change(placed(map I.decoded rs)(S(number h))(raw_node y))in Py.
   pose proof(@located_child _ _ _ 1(arrows_node ys)Ptr eq_refl)as Ps;change(placed(map I.decoded rs)(ends(map I.decoded rs)(S(number h)))(arrows_node ys))in Ps.
   pose proof(@located_size _ _ _ Py)as Lim;rewrite length_map in Lim;assert(Ln:length(increment h)=w)by(apply inc_width;lia).
   rewrite <-increment_value in Py,Ps;destruct(@next_job A w s a e(store t)h k ls o St E Lh Ln)as[f[N C1]].
   assert(V:good w rs(k,a,increment h))by(eapply good_job;[exact L|exact La|exact Ln|exact P|exact Py]).
   destruct(IH y(increment h)(((k,a),increment h)::ls)o (Forall_cons _ V Prior) Ln Py Ps)as[q[js[g[Go[Lq[Last[Jobs[Safe Cost]]]]]]]].
   exists q,js,(d+(f+g));split;[eapply W.link;[exact S0|];eapply W.link;eassumption|split;[exact Lq|split;[exact Last|split]]].
   + rewrite Jobs;cbn[logical rev map denoted];rewrite(@raw_read rs k x P),(@raw_read rs (increment h)y Py),Mark,<-app_assoc;reflexivity.
   + split;[exact Safe|cbn[length Nat.add Nat.mul]in *;lia].
Qed.
Lemma safe_inspect {A:Set} w rs t p x ys(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->placed(map I.decoded rs)(number p)(trail_node(x,ys))->
 exists q js d,W.path pos table(inspect_path(store t)(word p)o)d d(ended(store t)(word q)(jobs js)o)/\
 length q=w/\placed(map I.decoded rs)(number q)(raw_node(last_term x ys))/\
 map(denoted rs)js=rev(logical x ys)/\Forall(good w rs)js/\d<=(length ys+1)*(34*w+53).
Proof.
 intros M U Size L Pl;pose proof(@located_child _ _ _ 0(raw_node x)Pl eq_refl)as P;change(placed(map I.decoded rs)(S(number p))(raw_node x))in P.
 pose proof(@located_child _ _ _ 1(arrows_node ys) Pl eq_refl)as Ptr;change(placed(map I.decoded rs)(ends(map I.decoded rs)(S(number p)))(arrows_node ys))in Ptr.
 rewrite <-increment_value in P,Ptr;pose proof(@located_size _ _ _ P)as Lim;rewrite length_map,increment_value in Lim;assert(W':length(increment p)=w)by(apply inc_width;lia).
 destruct(@safe_walk A w rs t M U Size ys x(increment p)[]o (Forall_nil _) W' P Ptr)as[q[js[d[Run[W1[Last[Jobs[Safe C]]]]]]]].
 destruct(@inc A p(node(New Begin)[store t;o]))as[f[G K]];exists q,js,(f+(1+d));split;[eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Run]|].
 split;[exact W1|split;[exact Last|split;[now rewrite app_nil_r in Jobs|split;[exact Safe|nia]]]].
Qed.
Theorem checked_endpoints {A:Set} w rs t p q x xs y ys(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->
 placed(map I.decoded rs)(number p)(trail_node(x,xs))->placed(map I.decoded rs)(number q)(trail_node(y,ys))->
 exists b ls js d,W.path pos table(pair(store t)(word p)(word q)o)d d(output b(store t)(jobs ls)(jobs js)o)/\
 map(denoted rs)ls=rev(logical x xs)/\map(denoted rs)js=rev(logical y ys)/\Forall(good w rs)ls/\Forall(good w rs)js/\
 (b=true/\forallb mark_bit(map(denoted rs)ls)=true/\forallb mark_bit(map(denoted rs)js)=true <->fst(check_paths(x,xs)(y,ys))=true)/\
 d<=(length xs+length ys+nodes(raw_node(last_term y ys))+4)*(76*w+135).
Proof.
 intros M U Size Lp Lq Left Right;destruct(@safe_inspect A w rs t p x xs(node(New First)[word q;o]) M U Size Lp Left)as[z[ls[a[P[Z[LP[Es[Sl C]]]]]]]].
 destruct(@safe_inspect A w rs t q y ys(node(New Second)[word z;jobs ls;o]) M U Size Lq Right)as[z'[js[f[Q[Z'[RP[Fs[Sr K]]]]]]]].
 destruct(@compare_raw A w rs t z z'(last_term x xs)(last_term y ys)(node(New Observe)[jobs ls;jobs js;o]) M U Size Z Z' LP RP)as[b[d[T[B0 Cost]]]].
 exists b,ls,js,(a+(1+(f+(1+(d+1)))));split.
 - eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact T|apply W.one,W.firing;reflexivity].
 - split;[exact Es|split;[exact Fs|split;[exact Sl|split;[exact Sr|split;[|nia]]]]];rewrite Es,Fs,B0,endpoint_law,!all_rev;tauto.
Qed.
End Edges.

Inductive control:Set:=Check|Each(b:bool)|Marked(b:bool)|Right|Verdict(b:bool).
Inductive label:Set:=Old(s:RadixRAMMark.label)|New(c:control).
Definition cur s:=Old(RadixRAMMark.cur s).
Definition ptr s:=cur(RadixRAMCursor.paths s).
Definition pc s:=ptr(RadixRAMPaths.New s).
Definition alu c:=Old(RadixRAMMark.alu c).
Definition pos k:=match k with Old s=>RadixRAMMark.pos s|New(Verdict _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMMark.aux s|New Check|New(Verdict _)=>1|_=>2 end.
Definition word {A:Set} k:=rename Old(@RadixRAMMark.word A k).
Definition store {A:Set} t:=rename cur(@RadixRAMCursor.store A t).
Fixpoint jobs {A:Set}(xs:list RadixRAMPaths.triple):term label A:=match xs with []=>node(pc RadixRAMPaths.EmptyJobs)[]|((p,m),q)::js=>node(pc RadixRAMPaths.Job)[word p;word m;word q;jobs js]end.
Definition start {A:Set} m p q(o:term label A):=equation p(node(ptr(RadixRAMPaths.num Bits.Inc))[node(pc RadixRAMPaths.Begin)[m;node(pc RadixRAMPaths.First)[q;node(New Check)[o]]]]).
Definition runmark {A:Set} m p k q(o:term label A):=equation p(node(alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Plus false Eq))[k;node(Old(RadixRAMMark.New RadixRAMMark.Initial))[m;q;o]]).
Definition each {A:Set} b m ls(o:term label A):=equation ls(node(New(Each b))[m;o]).
Definition verdict {A:Set} b m(o:term label A):=equation(node(New(Verdict b))[m])o.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Check,Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.New(RadixRAMPaths.Pending b)))))))))))=>Some(each b (v 0) (v 1)(node(New Right)[(v 2);(v 3)]))
 |Each b,Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.New RadixRAMPaths.EmptyJobs))))))))))=>Some(verdict b (v 0) (v 1))
 |Each b,Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.New RadixRAMPaths.Job))))))))))=>Some(runmark (v 4) (v 0) (v 1) (v 2)(node(New(Marked b))[(v 3);(v 5)]))
 |Marked b,Old(RadixRAMMark.New(RadixRAMMark.Done v0))=>Some(each(b&&v0)(v 0) (v 1) (v 2))
 |Right,New(Verdict b)=>Some(each b (v 0) (v 1) (v 2))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMMark.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMMark.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMMark.control|-_=>destruct x|x:RadixRAMPaths.control|-_=>destruct x|x:control|-_=>destruct x end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMMark.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMMark.pos pos RadixRAMMark.aux aux RadixRAMMark.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMMark.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.




Lemma cur_rules x y:table(cur x)(cur y)=option_map(place cur)(RadixRAMCursor.table x y).
Proof. unfold cur;rewrite inherited,RadixRAMMark.cur_rules;destruct(RadixRAMCursor.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma ptr_rules x y:table(ptr x)(ptr y)=option_map(place ptr)(RadixRAMPaths.table x y).
Proof. unfold ptr;rewrite cur_rules,RadixRAMCursor.path_rules;destruct(RadixRAMPaths.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Local Ltac word_proof k := unfold word,RadixRAMMark.word,RadixRAMBranch.word,RadixRAMContract.word,RadixRAMArithmetic.word,RadixRAMSubstitute.word,RadixRAMPrefix.word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;let IH:=fresh in induction k as[|a k IH];cbn [stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMMark.word A k))=word k. Proof. word_proof k. Qed.
Lemma cur_word {A D:Set} k(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.word A k))=word k. Proof. word_proof k. Qed.
Lemma ptr_word {A D:Set} k(f:A->term label D):sub_term f(rename ptr(@RadixRAMPaths.word A k))=word k. Proof. word_proof k. Qed.
Lemma lift_cur_word {A:Set} k:rename cur(@RadixRAMCursor.word A k)=word k. Proof. word_proof k. Qed.
Lemma cur_value {A D:Set} r(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.val A r))=rename cur(@RadixRAMCursor.val D r).
Proof. destruct r as[[[s a]e]|];[rewrite !RadixRAMCursor.val_view;cbn[rename sub_term map];now rewrite !cur_word,!lift_cur_word|reflexivity]. Qed.
Lemma cur_store {A D:Set} t(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite cur_value.
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.



Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@RadixRAMMark.store A t))=store t.
Proof. unfold RadixRAMMark.store;rewrite rename_twice;apply cur_store. Qed.
Lemma ptr_store {A D:Set} t(f:A->term label D):sub_term f(rename ptr(@RadixRAMPaths.store A t))=store t.
Proof. rewrite <-(@cur_store A D t f);unfold RadixRAMCursor.store;rewrite !rename_twice;reflexivity. Qed.
Lemma ptr_jobs {A D:Set} xs(f:A->term label D):sub_term f(rename ptr(@RadixRAMPaths.jobs A xs))=jobs xs.
Proof. induction xs as[|[[p k]q]xs IH];[reflexivity|cbn[RadixRAMPaths.jobs rename sub_term map];now rewrite !ptr_word,IH]. Qed.
Definition edge_size(j:ClosedTarget.tree*nat*ClosedTarget.tree):=let '(x,_,y):=j in ClosedTarget.size x+ClosedTarget.size y+1.
Definition mass ls:=fold_right(fun j n=>edge_size j+n)0 ls.
Lemma one {A:Set} w rs t p k q(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->Edges.good w rs(p,k,q)->
 let edge:=RadixRAMPaths.denoted rs(p,k,q)in exists n,W.path pos table(runmark(store t)(word p)(word k)(word q)o)n n(equation(node(Old(RadixRAMMark.New(RadixRAMMark.Done(RadixRAMPaths.mark_bit edge))))[store t])o)/\n<=edge_size edge*(515*w+1030).
Proof. intros M U Size[L[K[Q[X Y]]]]edge;destruct(@RadixRAMMark.raw_mark unit w rs t p k q _ _(var tt)M U Size L K Q X Y)as[n[P C]];exists n;split;[|exact C].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMMark.pos pos RadixRAMMark.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G.
 cbn[RadixRAMMark.start RadixRAMMark.done_ graft place rename sub_graph sub_term map]in G;now rewrite !sub_word,!sub_store in G. Qed.
Lemma list_check {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 forall js,Forall(Edges.good w rs)js->forall b(o:term label A),let vals:=map(RadixRAMPaths.denoted rs)js in
 exists n,W.path pos table(each b(store t)(jobs js)o)n n(verdict(b&&forallb RadixRAMPaths.mark_bit vals)(store t)o)/\n<=(mass vals+1)*(518*w+1035).
Proof. intros M U Size js All;induction All as[|[[p k]q]js V F IH];intros b o;cbn zeta.
 - rewrite andb_true_r;exists 1;split;[apply W.one,W.firing;reflexivity|cbn[mass fold_right map];lia].
 - set(e:=RadixRAMPaths.denoted rs(p,k,q));set(test:=RadixRAMPaths.mark_bit e).
   destruct(@one A w rs t p k q(node(New(Marked b))[jobs js;o])M U Size V)as[n[P C]];fold e test in P,C.
   destruct(IH(b&&test)o)as[j[J Bound]];exists(1+(n+(1+j)));split.
   + cbn[map forallb];fold e test;rewrite andb_assoc;eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|exact J].
   + unfold mass in *;cbn[map fold_right];fold e;assert(E:0<edge_size e)by(unfold e;cbn[edge_size RadixRAMPaths.denoted];lia);change(n<=edge_size e*(515*w+1030))in C;lia. Qed.
Lemma append_mass xs:forall ys,mass(xs++ys)=mass xs+mass ys.
Proof. unfold mass;induction xs;intro ys;cbn;[reflexivity|rewrite IHxs;lia]. Qed.
Lemma rev_mass xs:mass(rev xs)=mass xs.
Proof. induction xs as[|a xs IH];[reflexivity|];cbn[rev];rewrite append_mass,IH;unfold mass;cbn[fold_right];lia. Qed.
Lemma logical_mass xs:forall x,mass(RadixRAMPaths.logical x xs)<=ClosedTarget.size x+2*MarkedCursor.work_arrows xs.
Proof. induction xs as[|[m y]xs IH];intro x;[cbn;lia|].
 specialize(IH y);cbn[RadixRAMPaths.logical];change(edge_size(x,m,y)+mass(RadixRAMPaths.logical y xs)<=ClosedTarget.size x+2*(1+ClosedTarget.size y+MarkedCursor.work_arrows xs));cbn[edge_size MarkedCursor.work_arrows fold_right snd]in IH|-*;lia. Qed.
Lemma length_arrows(xs:list(nat*ClosedTarget.tree)):length xs<=MarkedCursor.work_arrows xs.
Proof. induction xs as[|[m y]xs IH];[cbn;lia|change(S(length xs)<=1+ClosedTarget.size y+MarkedCursor.work_arrows xs);lia]. Qed.
Lemma last_size xs:forall x,ClosedTarget.size(RadixRAMPaths.last_term x xs)<=ClosedTarget.size x+MarkedCursor.work_arrows xs.
Proof. induction xs as[|[m y]xs IH];intro x;[cbn;lia|];specialize(IH y);change(ClosedTarget.size(RadixRAMPaths.last_term y xs)<=ClosedTarget.size x+(1+ClosedTarget.size y+MarkedCursor.work_arrows xs));lia. Qed.
Theorem raw_paths {A:Set} w rs t p q x xs y ys(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->
 placed(map I.decoded rs)(number p)(trail_node(x,xs))->placed(map I.decoded rs)(number q)(trail_node(y,ys))->
 exists n,W.path pos table(start(store t)(word p)(word q)o)n n(verdict(fst(MarkedCursor.check_paths(x,xs)(y,ys)))(store t)o)/\
 n<=(nodes(trail_node(x,xs))+nodes(trail_node(y,ys))+1)*(1300*w+2600).
Proof.
 intros M U Size P Q Px Py;destruct(@Edges.checked_endpoints unit w rs t p q x xs y ys(var tt)M U Size P Q Px Py)as[b[ls[js[d[Both[L[R[Sl[Sr[Law D]]]]]]]]]].
 pose proof(@W.transferred _ _ _ _ ptr(fun _:unit=>node(New Check)[o])RadixRAMPaths.pos pos RadixRAMPaths.table table(fun _=>eq_refl)ptr_rules _ _ _ _ Both)as Steps.
 cbn[RadixRAMPaths.pair RadixRAMPaths.inspect_path RadixRAMPaths.output graft place rename sub_graph sub_term map]in Steps;rewrite !ptr_word,!ptr_store,!ptr_jobs in Steps.
 set(lok:=forallb RadixRAMPaths.mark_bit(map(RadixRAMPaths.denoted rs)ls));set(rok:=forallb RadixRAMPaths.mark_bit(map(RadixRAMPaths.denoted rs)js)).
 destruct(@list_check A w rs t M U Size ls Sl b(node(New Right)[jobs js;o]))as[i[I0 C1]];destruct(@list_check A w rs t M U Size js Sr (b&&lok)o)as[j[J C2]].
 fold lok in I0;fold rok in J;assert(E:(b&&lok)&&rok=fst(MarkedCursor.check_paths(x,xs)(y,ys)))by(apply Bool.eq_true_iff_eq;rewrite !andb_true_iff;unfold lok,rok;tauto).
 rewrite <-E;exists(d+(1+(i+(1+j))));split.
 - eapply W.link;[exact Steps|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact I0|];eapply W.link;[apply W.one,W.firing;reflexivity|exact J].
 - cbn zeta in C1,C2;rewrite L,rev_mass in C1;rewrite R,rev_mass in C2.
   pose proof(logical_mass xs x)as ML;pose proof(logical_mass ys y)as MR;pose proof(length_arrows xs)as AL;pose proof(length_arrows ys)as AR;pose proof(last_size ys y)as Last.
   rewrite CompactRecords.raw_length in D;rewrite !CompactRecords.path_length;unfold MarkedCursor.path_cost;cbn[fst snd].
   assert(Lb:(mass(RadixRAMPaths.logical x xs)+1)*(518*w+1035)<=(ClosedTarget.size x+2*MarkedCursor.work_arrows xs+1)*(518*w+1035))by(apply Nat.mul_le_mono_r;lia).
   assert(Rb:(mass(RadixRAMPaths.logical y ys)+1)*(518*w+1035)<=(ClosedTarget.size y+2*MarkedCursor.work_arrows ys+1)*(518*w+1035))by(apply Nat.mul_le_mono_r;lia).
   assert(Eb:(length xs+length ys+ClosedTarget.size(RadixRAMPaths.last_term y ys)+4)*(76*w+135)<=
       (MarkedCursor.work_arrows xs+2*MarkedCursor.work_arrows ys+ClosedTarget.size y+4)*(76*w+135))by(apply Nat.mul_le_mono_r;lia).
   clear -C1 C2 D Lb Rb Eb;lia. Qed.
Definition controls:=[Check;Each true;Each false;Marked true;Marked false;Right;Verdict true;Verdict false].
Definition labels:=map Old RadixRAMMark.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMMark.finite_signature|right;apply in_map];destruct c;try destruct b;cbn;tauto. Qed.
Print Assumptions list_check.
Print Assumptions raw_paths.
Print Assumptions signature.
Print Assumptions finite_signature.
