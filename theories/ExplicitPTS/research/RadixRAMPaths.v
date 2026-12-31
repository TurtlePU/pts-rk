From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout
 MarkedCursor RecordContents CompactMachine BorrowedCursor.
From PTSrk.ExplicitPTS.research Require RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive control:Set:=EmptyJobs|Job|Seek|Seeking|Fetch|Pulled|Data|StepEnd|Next|Save|Ended|Drop|Resume|Begin|First|Second|Observe|Pending(b:bool).
Inductive label:Set:=Old(s:RadixRAMLiteral.label)|New(c:control).
Definition child_l s:=Old(RadixRAMLiteral.child_l s).
Definition tr s:=Old(RadixRAMLiteral.tr s).
Definition row s:=Old(RadixRAMLiteral.row s).
Definition num s:=Old(RadixRAMLiteral.num s).
Definition pos k:=match k with Old s=>RadixRAMLiteral.pos s|New EmptyJobs|New Job|New Ended|New(Pending _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMLiteral.aux s|New EmptyJobs=>0|New Drop|New Begin|New First=>2
 |New Job|New Fetch|New Pulled|New Resume=>4|New Data|New Next|New Save=>5|New StepEnd=>6|_=>3 end.
Definition word {A:Set} k:=rename Old(@RadixRAMLiteral.word A k).
Definition store {A:Set} t:=rename Old(@RadixRAMLiteral.store A t).
Definition val {A:Set} r:=rename Old(@RadixRAMLiteral.val A r).
Definition triple:=((list bool*list bool)*list bool)%type.
Fixpoint jobs {A:Set} (xs:list triple):term label A:=match xs with []=>node(New EmptyJobs)[]|((p,k),q)::rs=>node(New Job)[word p;word k;word q;jobs rs]end.
Definition ens {A:Set} t k(o:term label A):=equation(node(child_l RadixRAMChild.State)[t;k])(node(child_l(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[o]).
Definition crawl {A:Set} t k js(o:term label A):=equation k(node(row Rows.Copy)[node(New Seek)[t;js;o]]).
Definition ended {A:Set} t k js(o:term label A):=equation(node(New Ended)[t;k;js])o.
Fixpoint trash {A:Set} (xs:list(term label A))(o:term label A):=match xs with []=>o|x::ys=>node(New Drop)[x;trash ys o]end.
Definition is_step s:=match S.F.tag_of s with Framing.step _=>true|_=>false end.
Definition awaiting {A:Set} s a e t link curr js(o:term label A):=if is_step s then equation e(node(child_l RadixRAMChild.Discard)[node(New StepEnd)[a;t;link;curr;js;o]])
 else ended t curr js(trash[a;e;link]o).
Definition inspect_path {A:Set} t k(o:term label A):=equation k(node(num Bits.Inc)[node(New Begin)[t;o]]).
Definition pair {A:Set} t l r(o:term label A):=inspect_path t l(node(New First)[r;o]).
Definition compare_roots {A:Set} t p q(o:term label A):=equation p(node(row Rows.Copy)[node(Old(RadixRAMLiteral.New RadixRAMLiteral.BoundsL))[t;q;o]]).
Definition output {A:Set} b t lj rj(o:term label A):=equation(node(New(Pending b))[t;lj;rj])o.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Seek,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))=>Some(ens (v 2) (v 0)(node(New Seeking)[(v 1);(v 3);(v 4)]))
 |Seeking,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.State)))=>Some(equation (v 1)(node(row Rows.Copy)[node(New Fetch)[(v 0);(v 2);(v 3);(v 4)]]))
 |Fetch,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))=>Some(equation (v 2)(node(tr RadixRAMTrie.Read)[(v 0);node(New Pulled)[(v 1);(v 3);(v 4);(v 5)]]))
 |Pulled,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))))=>Some(equation (v 1)(node(New Data)[(v 0);(v 2);(v 3);(v 4);(v 5)]))
 |Data,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))))=>Some(awaiting s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
 |StepEnd,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))=>Some(equation (v 2)(node(num Bits.Inc)[node(New Next)[(v 0);(v 1);(v 3);(v 4);(v 5)]]))
 |Next,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true)))))))))))))=>Some(equation (v 0)(node(row Rows.Copy)[node(New Save)[(v 1);(v 2);(v 3);(v 4);(v 5)]]))
 |Save,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))=>Some(crawl (v 3) (v 0)(node(New Job)[(v 4);(v 2);(v 1);(v 5)])(v 6))
 |Drop,New Ended=>Some(equation (v 3)(node(child_l RadixRAMChild.Discard)[node(New Resume)[(v 0);(v 1);(v 2);(v 4)]]))
 |Resume,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))=>Some(ended (v 0) (v 1) (v 2) (v 3))
 |Begin,Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true)))))))))))))=>Some(crawl (v 1) (v 0)(node(New EmptyJobs)[])(v 2))
 |First,New Ended=>Some(inspect_path (v 0) (v 3)(node(New Second)[(v 1);(v 2);(v 4)]))
 |Second,New Ended=>Some(compare_roots (v 0) (v 3) (v 1)(node(New Observe)[(v 4);(v 2);(v 5)]))
 |Observe,Old(RadixRAMLiteral.New(RadixRAMLiteral.Bit b))=>Some(output b (v 0) (v 1) (v 2) (v 3))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMLiteral.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMLiteral.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p && negb(pos(New c)) && conserved(free_names g)(seq 0(aux p+aux(New c))) &&bound_ok g && graph_arity aux g &&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x|x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x
 |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x|x:control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x
 |x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMLiteral.control|-_=>destruct x|x:Bits.op|-_=>destruct x end;try reflexivity.
 all:try solve[destruct(is_step id)eqn:K;unfold tested,fresh_rules,awaiting;now rewrite K].
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMLiteral.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMLiteral.pos pos RadixRAMLiteral.aux aux RadixRAMLiteral.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMLiteral.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMLiteral.word A k))=word k.
Proof. unfold word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma val_view {A:Set} s a e:@val A(Some(s,a,e))=node(tr(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val;rewrite RadixRAMLiteral.val_view;reflexivity. Qed.
Lemma sub_val {A D:Set} r(f:A->term label D):sub_term f(rename Old(@RadixRAMLiteral.val A r))=val r.
Proof. destruct r as[[[s a]e]|];[rewrite RadixRAMLiteral.val_view,val_view;cbn[rename sub_term map];rewrite !sub_word|];reflexivity. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@RadixRAMLiteral.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(RadixRAMLiteral.tr RadixRAMTrie.Tip)[RadixRAMLiteral.val(Some(s,a,e))]))=
    rename Old(node(RadixRAMLiteral.tr RadixRAMTrie.Tip)[RadixRAMLiteral.val(Some(s,a,e))]));cbn[rename sub_term map];rewrite sub_val;reflexivity.
 - change(sub_term f(rename Old(node(RadixRAMLiteral.tr RadixRAMTrie.Pair)[RadixRAMLiteral.store l;RadixRAMLiteral.store r]))=
    rename Old(node(RadixRAMLiteral.tr RadixRAMTrie.Pair)[RadixRAMLiteral.store l;RadixRAMLiteral.store r]));cbn[rename sub_term map];now rewrite L,R'.
Qed.
Local Ltac lift_path o P := let R:=fresh "R" in pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMLiteral.pos pos RadixRAMLiteral.table table(fun _=>eq_refl)inherited _ _ _ _ P)as R;
 cbn[RadixRAMLiteral.result RadixRAMLiteral.compare_at graft place rename sub_graph sub_term map]in R;rewrite ?sub_word,?sub_store,?sub_val in R;exact R.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)
 (equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMLiteral.copy unit k(var tt))as P;lift_path o P. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(child_l RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)
 (equation(node(child_l RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMLiteral.erase unit bs(var tt))as P;lift_path o P. Qed.
Lemma inc {A:Set} k(o:term label A):exists d,W.path pos table(equation(word k)(node(num Bits.Inc)[o]))d d(equation(node(num(Bits.Return true))[word(increment k)])o)/\d<=2*length k+1.
Proof. destruct(@RadixRAMLiteral.increment_word unit k(var tt))as[d[P C]];exists d;split;[lift_path o P|assumption]. Qed.
Lemma fetch_end {A:Set} w rs t k(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(ens(store t)(word k)o)d d(equation(node(child_l RadixRAMChild.State)[store t;word(RadixRAMChild.end_word rs k)])o)/\d<=11*w+17.
Proof. intros M U L;destruct(@RadixRAMLiteral.fetch_end unit w rs t k(var tt) M U L)as[d[P C]];exists d;split;[lift_path o P|assumption]. Qed.
Lemma read_at {A:Set} w k t rs(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(store t)(node(tr RadixRAMTrie.Read)[word k;o]))d d
 (equation(node(tr RadixRAMTrie.Reply)[store t;val(nth_error rs(number k))])o)/\d<=7*w+8.
Proof. intros M U L;destruct(@RadixRAMLiteral.read_at unit w k t rs(var tt) M U L)as[d[P C]];exists d;split;[lift_path o P|assumption]. Qed.
Lemma compare_raw {A:Set} w rs t p q x y(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->
 placed(map I.decoded rs)(number p)(raw_node x)->placed(map I.decoded rs)(number q)(raw_node y)->
 exists b d,W.path pos table(compare_roots(store t)(word p)(word q)o)d d(equation(node(Old(RadixRAMLiteral.New(RadixRAMLiteral.Bit b)))[store t])o)/\
 (b=true<->x=y)/\d<=(nodes(raw_node y)+1)*(76*w+130).
Proof. intros M U Bound K L P Q;destruct(@RadixRAMLiteral.raw_comparison unit w rs t p q x y(var tt) M U Bound K L P Q)as[b[d[T[Law C]]]];exists b,d;split;[lift_path o T|auto]. Qed.
Lemma cleanup {A:Set} t k js bs(o:term label A):exists d,W.path pos table(ended t k js(trash(map (@word A)bs)o))d d(ended t k js o)/\d<=fold_right (fun k a=>length k+3+a) 0 bs.
Proof. induction bs as[|x xs IH];[exists 0;split;[constructor|cbn;lia]|].
 destruct IH as[d[P C]];exists(1+((1+length x)+(1+d)));split;[|cbn[fold_right];lia].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|exact P]. Qed.
Lemma dispatch {A:Set} s(a e t link curr js o:term label A):W.path pos table(equation(node(tr(RadixRAMTrie.Value s))[a;e])(node(New Data)[t;link;curr;js;o]))1 1
 (awaiting s a e t link curr js o).
Proof. apply W.one,W.firing;change (Some(sub_graph (load (node(tr(RadixRAMTrie.Value s))[a;e]) [a;e;t;link;curr;js;o])
  (awaiting s(var 0)(var 1)(var 2)(var 3)(var 4)(var 5)(var 6)))=Some(awaiting s a e t link curr js o)).
 unfold awaiting;destruct(is_step s);reflexivity. Qed.
Lemma locate {A:Set} w rs t k js s a e(o:term label A):let h:=RadixRAMChild.end_word rs k in
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->nth_error rs(number h)=Some(s,a,e)->
 exists d,W.path pos table(crawl(store t)(word k)js o)d d(awaiting s(word a)(word e)(store t)(word h)(word k)js o)/\d<=24*w+34.
Proof. intros h M U L At;pose proof(@RadixRAMChild.end_width w rs k U L)as H;fold h in H.
 destruct(@fetch_end A w rs t k(node(New Seeking)[word k;js;o]) M U L)as[d[P C]];fold h in P.
 destruct(@read_at A w h t rs(node(New Pulled)[word h;word k;js;o]) M U H)as[b[Q K]];rewrite At,val_view in Q.
 exists((1+2*length k)+(1+(d+(1+((1+2*length h)+(1+(b+(1+1))))))));split;[|lia].
 eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|].
 eapply W.link;[apply W.one,W.firing;reflexivity|apply dispatch]. Qed.
Lemma inc_width w k:length k=w->S(number k)<2^w->length(increment k)=w.
Proof. intros K H;pose proof (RadixRAMBuild.inc_length k);assert(L:length(increment k)<=w)by(apply S.F.increment_fits;lia);lia. Qed.
Lemma next_job {A:Set} w s a e t h k ls(o:term label A):is_step s=true->length e=w->length h=w->length(increment h)=w->
 exists d,W.path pos table(awaiting s(word a)(word e)t(word h)(word k)(jobs ls)o)d d
 (crawl t(word(increment h))(jobs(((k,a),increment h)::ls))o)/\d<=5*w+8.
Proof. intros Tag E H L;unfold awaiting;rewrite Tag.
 destruct(@inc A h(node(New Next)[word a;t;word k;jobs ls;o]))as[d[P C]];exists((1+length e)+(1+(d+(1+((1+2*length(increment h))+1)))));split;[|lia].
 eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];
 eapply W.link;[apply copy|apply W.one,W.firing;reflexivity]. Qed.
Lemma end_job {A:Set} w s a e t h k js(o:term label A):is_step s=false->length a=w->length e=w->length h=w->
 exists d,W.path pos table(awaiting s(word a)(word e)t(word h)k js o)d d(ended t k js o)/\d<=3*w+9.
Proof. intros N A1 E H;unfold awaiting;rewrite N;destruct(@cleanup A t k js[a;e;h]o)as[d[P C]];exists d;split;[exact P|cbn[fold_right]in C;lia]. Qed.
Definition raw_at rs k:=RecordRequests.ordinary(RecordContents.contents_at(map I.decoded rs))(number k).
Definition denoted rs (j:triple):=let '(p,m,q):=j in ((raw_at rs p,number m),raw_at rs q).
Fixpoint logical (s:ClosedTarget.tree)(xs:list(nat*ClosedTarget.tree)):=match xs with []=>[]|(m,z)::ys=>((s,m),z)::logical z ys end.
Fixpoint last_term (s:ClosedTarget.tree)(xs:list(nat*ClosedTarget.tree)):=match xs with []=>s|(_,z)::ys=>last_term z ys end.
Lemma raw_read rs p x:placed(map I.decoded rs)(number p)(raw_node x)->raw_at rs p=x.
Proof. exact(proj1(RecordContents.contents_laws(map I.decoded rs)) _ _). Qed.
Lemma row_head w rs p x:Forall(I.uniform w)rs->placed(map I.decoded rs)p x->exists s a e,
 nth_error rs p=Some(s,a,e)/\S.scope_tag(s,a)=top x/\length a=w/\length e=w.
Proof. intros U Pl;pose proof(@located_head _ _ _ Pl)as N;rewrite nth_error_map in N;destruct(nth_error rs p)as[[[s a]e]|]eqn:At;try discriminate.
 exists s,a,e;split;[reflexivity|split;[change(Some(Framing.Cell(Some(S.scope_tag(s,a)))(number e))=Some(Framing.Cell(Some(top x))(p+nodes x)))in N;congruence|exact(proj1(Forall_forall _ _)U _ (nth_error_In _ _ At))]]. Qed.
Lemma known_done s a:S.scope_tag(s,a)=Framing.done->is_step s=false.
Proof. unfold S.scope_tag,is_step;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);congruence. Qed.
Lemma known_step s a m:S.scope_tag(s,a)=Framing.step m->is_step s=true /\number a=m.
Proof. unfold S.scope_tag,is_step;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);intuition congruence. Qed.
Theorem walk_path {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 forall ys x k ls(o:term label A),length k=w->placed(map I.decoded rs)(number k)(raw_node x)->
 placed(map I.decoded rs)(ends(map I.decoded rs)(number k))(arrows_node ys)->
 exists q js d,W.path pos table(crawl(store t)(word k)(jobs ls)o)d d(ended(store t)(word q)(jobs js)o)/\
 length q=w/\placed(map I.decoded rs)(number q)(raw_node(last_term x ys))/\
 map(denoted rs)js=rev(logical x ys)++map(denoted rs)ls/\d<=(length ys+1)*(32*w+50).
Proof.
 intros M U Size ys;induction ys as[|[m y]ys IH];intros x k ls o L P Ptr.
 all:set(h:=RadixRAMChild.end_word rs k);assert(Lh:length h=w)by(apply RadixRAMChild.end_width;auto);assert(H:number h=ends(map I.decoded rs)(number k))by(apply RadixRAMChild.end_exact);
 rewrite <-H in Ptr;destruct(@row_head w rs (number h) _ U Ptr)as[s[a[e[At[Tag[La E]]]]]];destruct(@locate A w rs t k(jobs ls)s a e o M U L At)as[d[S0 C0]];fold h in S0.
 - apply known_done in Tag;destruct(@end_job A w s a e(store t)h(word k)(jobs ls)o Tag La E Lh)as[f[Finish C]].
   exists k,ls,(d+f);split;[eapply W.link;eassumption|split;[exact L|split;[exact P|split;[reflexivity|cbn[length Nat.add Nat.mul];lia]]]].
 - apply known_step in Tag as[St Mark].
   pose proof(@located_child _ _ _ 0(raw_node y)Ptr eq_refl)as Py;change(placed(map I.decoded rs)(S(number h))(raw_node y))in Py.
   pose proof(@located_child _ _ _ 1(arrows_node ys)Ptr eq_refl)as Ps;change(placed(map I.decoded rs)(ends(map I.decoded rs)(S(number h)))(arrows_node ys))in Ps.
   pose proof(@located_size _ _ _ Py)as Lim;rewrite length_map in Lim;assert(Ln:length(increment h)=w)by(apply inc_width;lia).
   rewrite <-increment_value in Py,Ps;destruct(@next_job A w s a e(store t)h k ls o St E Lh Ln)as[f[N C1]].
   destruct(IH y(increment h)(((k,a),increment h)::ls)o Ln Py Ps)as[q[js[g[Go[Lq[Last[Jobs Cost]]]]]]].
   exists q,js,(d+(f+g));split;[eapply W.link;[exact S0|];eapply W.link;eassumption|split;[exact Lq|split;[exact Last|split]]].
   + rewrite Jobs;cbn[logical rev map denoted];rewrite(@raw_read rs k x P),(@raw_read rs (increment h)y Py),Mark,<-app_assoc;reflexivity.
   + cbn[length Nat.add Nat.mul]in *;lia.
Qed.
Theorem inspect {A:Set} w rs t p x ys(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->placed(map I.decoded rs)(number p)(trail_node(x,ys))->
 exists q js d,W.path pos table(inspect_path(store t)(word p)o)d d(ended(store t)(word q)(jobs js)o)/\
 length q=w/\placed(map I.decoded rs)(number q)(raw_node(last_term x ys))/\
 map(denoted rs)js=rev(logical x ys)/\d<=(length ys+1)*(34*w+53).
Proof.
 intros M U Size L Pl;pose proof(@located_child _ _ _ 0(raw_node x)Pl eq_refl)as P;change(placed(map I.decoded rs)(S(number p))(raw_node x))in P.
 pose proof(@located_child _ _ _ 1(arrows_node ys) Pl eq_refl)as Ptr;change(placed(map I.decoded rs)(ends(map I.decoded rs)(S(number p)))(arrows_node ys))in Ptr.
 rewrite <-increment_value in P,Ptr;pose proof(@located_size _ _ _ P)as Lim;rewrite length_map,increment_value in Lim;assert(W':length(increment p)=w)by(apply inc_width;lia).
 destruct(@walk_path A w rs t M U Size ys x(increment p)[]o W' P Ptr)as[q[js[d[Run[W1[Last[Jobs C]]]]]]].
 destruct(@inc A p(node(New Begin)[store t;o]))as[f[G K]];exists q,js,(f+(1+d));split;[eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Run]|].
 split;[exact W1|split;[exact Last|split;[now rewrite app_nil_r in Jobs|nia]]].
Qed.
Definition mark_bit (j:ClosedTarget.tree*nat*ClosedTarget.tree):=let '(a,m,b):=j in fst(check_mark(build a)m b).
Lemma list_follows ys:forall x,fst(follow x ys)=if forallb mark_bit(logical x ys)then Some(last_term x ys)else None.
Proof. induction ys as[|[m y]ys IH];intro x;[reflexivity|cbn[follow logical mark_bit forallb]].
 destruct(check_mark(build x)m y)as[[|]z]eqn:K;cbn;[specialize(IH y);destruct(follow y ys)as[r n];exact IH|reflexivity]. Qed.
Lemma endpoint_law x xs y ys:fst(check_paths(x,xs)(y,ys))=true <->
 forallb mark_bit(logical x xs)=true /\forallb mark_bit(logical y ys)=true /\last_term x xs=last_term y ys.
Proof. pose proof(list_follows xs x)as L;pose proof(list_follows ys y)as R;unfold check_paths;cbn[fst snd].
 destruct(follow x xs)as[l a],(follow y ys)as[r b];cbn[fst]in L,R;destruct(forallb mark_bit(logical x xs)),(forallb mark_bit(logical y ys));subst l r;cbn;try intuition congruence.
 destruct(test_job(unshifted(last_term x xs))(last_term y ys))as[v k]eqn:Cmp;cbn[fst];pose proof(proj1(test_job_spec(unshifted(last_term x xs))(last_term y ys)))as H;rewrite Cmp in H;cbn[fst interpretation]in H;tauto. Qed.
Lemma all_rev {Z:Type}(f:Z->bool) xs:forallb f(rev xs)=forallb f xs.
Proof. induction xs as[|a xs IH];[reflexivity|cbn[rev forallb];rewrite forallb_app,IH;cbn;now rewrite andb_true_r,andb_comm]. Qed.
Theorem checked_endpoints {A:Set} w rs t p q x xs y ys(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->
 placed(map I.decoded rs)(number p)(trail_node(x,xs))->placed(map I.decoded rs)(number q)(trail_node(y,ys))->
 exists b ls js d,W.path pos table(pair(store t)(word p)(word q)o)d d(output b(store t)(jobs ls)(jobs js)o)/\
 map(denoted rs)ls=rev(logical x xs)/\map(denoted rs)js=rev(logical y ys)/\
 (b=true/\forallb mark_bit(map(denoted rs)ls)=true/\forallb mark_bit(map(denoted rs)js)=true <->fst(check_paths(x,xs)(y,ys))=true)/\
 d<=(length xs+length ys+nodes(raw_node(last_term y ys))+4)*(76*w+135).
Proof.
 intros M U Size Lp Lq Left Right;destruct(@inspect A w rs t p x xs(node(New First)[word q;o]) M U Size Lp Left)as[z[ls[a[P[Z[LP[Es C]]]]]]].
 destruct(@inspect A w rs t q y ys(node(New Second)[word z;jobs ls;o]) M U Size Lq Right)as[z'[js[f[Q[Z'[RP[Fs K]]]]]]].
 destruct(@compare_raw A w rs t z z'(last_term x xs)(last_term y ys)(node(New Observe)[jobs ls;jobs js;o]) M U Size Z Z' LP RP)as[b[d[T[B0 Cost]]]].
 exists b,ls,js,(a+(1+(f+(1+(d+1)))));split.
 - eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact T|apply W.one,W.firing;reflexivity].
 - split;[exact Es|split;[exact Fs|split;[|nia]]];rewrite Es,Fs,B0,endpoint_law,!all_rev;tauto.
Qed.
Definition controls:=[EmptyJobs;Job;Seek;Seeking;Fetch;Pulled;Data;StepEnd;Next;Save;Ended;Drop;Resume;Begin;First;Second;Observe;Pending false;Pending true].
Definition labels:=map Old RadixRAMLiteral.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMLiteral.finite_signature|right;apply in_map];destruct c;try destruct b;cbn;tauto. Qed.
Print Assumptions checked_endpoints.
Print Assumptions inspect.
Print Assumptions signature.
Print Assumptions finite_signature.
