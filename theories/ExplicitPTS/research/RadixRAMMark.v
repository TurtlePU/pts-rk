From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout Intervals MarkedCursor BorrowedCursor.
From PTSrk.ExplicitPTS.research Require RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive control:Set:=Initial|Position|Redex|Function|Src|Dst(k:ClosedTarget.op)|Side|Sibling|Contracted|Trash|Freed(b:bool)|Done(b:bool).
Inductive label:Set:=Old(s:RadixRAMBranch.label)|New(c:control).
Definition cur s:=Old(RadixRAMBranch.cur s).
Definition ct s:=Old(RadixRAMBranch.Old s).
Definition lit s:=cur(RadixRAMCursor.paths(RadixRAMPaths.Old s)).
Definition row c:=Old(RadixRAMBranch.row c).
Definition drop c:=Old(RadixRAMBranch.drop c).
Definition alu c:=Old(RadixRAMBranch.alu c).
Definition bc c:=Old(RadixRAMBranch.New c).
Definition pos k:=match k with Old s=>RadixRAMBranch.pos s|New(Done _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMBranch.aux s|New(Done _)|New Contracted=>1|New Redex|New Trash|New(Freed _)=>2
 |New Initial|New Position|New Function|New Src=>3|New Side=>5|_=>4 end.
Definition word {A:Set} k:=rename Old(@RadixRAMBranch.word A k).
Definition store {A:Set} t:=rename cur(@RadixRAMCursor.store A t).
Definition done_ {A:Set} b m(o:term label A):=equation(node(New(Done b))[m])o.
Fixpoint trash {A:Set}(xs:list(term label A))(o:term label A):=match xs with []=>o|x::ys=>node(New Trash)[x;trash ys o]end.
Definition fail {A:Set} m xs(o:term label A):=done_ false m(trash xs o).
Definition open_root {A:Set} m p(o:term label A):=equation p(node(row Rows.Copy)[node(bc RadixRAMBranch.Save)[m;o]]).
Definition ordered {A:Set} x y(o:term label A):=equation x(node(alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[y;node(bc RadixRAMBranch.DropOrder)[o]]).
Definition compare_at {A:Set} m p q(o:term label A):=equation p(node(row Rows.Copy)[node(lit(RadixRAMLiteral.New RadixRAMLiteral.BoundsL))[m;q;o]]).
Definition contraction {A:Set} m b v t(o:term label A):=equation b(node(ct(RadixRAMContract.base RadixRAMBuild.Zero))[node(ct(RadixRAMContract.New RadixRAMContract.Seed))[m;v;t;o]]).
Definition walk {A:Set} m g p q(o:term label A):=ordered g p(node(New Position)[m;q;o]).
Definition start {A:Set} m p k q(o:term label A):=equation p(node(alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Plus false Eq))[k;node(New Initial)[m;q;o]]).
Definition initialize {A:Set} b m g p k q(o:term label A):=if b:bool then fail m[g;p;k;q]o else walk m g p q(trash[k]o).
Definition position {A:Set} ord m g p q(o:term label A):=match ord with Eq=>open_root m p(node(New Redex)[q;trash[g]o])
 |Gt=>open_root m p(node(New Src)[g;q;o])|Lt=>fail m[g;p;q]o end.
Definition require_app {A:Set} k m l r q(o:term label A):=match k with ClosedTarget.app_tag=>open_root m l(node(New Function)[r;q;o])|_=>fail m[l;r;q]o end.
Definition require_lam {A:Set} k m l r v t(o:term label A):=match k with ClosedTarget.lam_tag=>contraction m r v t(node(New Contracted)[trash[l]o])
 |_=>fail m[l;r;v;t]o end.
Definition pair {A:Set} k j m a b c d g(o:term label A):=if ClosedTarget.op_eq k j then ordered g b(node(New Side)[a;c;d;m;o])else fail m[a;b;c;d;g]o.
Definition choose {A:Set} ord m a b c d g(o:term label A):=match ord with Lt=>compare_at m b d(node(New Sibling)[g;a;c;o])
 |Eq|Gt=>compare_at m a c(node(New Sibling)[g;b;d;o])end.
Definition resume {A:Set} b m g p q(o:term label A):=if b:bool then walk m g p q o else fail m[g;p;q]o.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Initial,Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned carry _)))))))))=>Some(initialize carry (v 3) (v 0) (v 1) (v 2) (v 4) (v 5))
 |Position,Old(RadixRAMBranch.New(RadixRAMBranch.Order ord))=>Some(position ord (v 2) (v 0) (v 1) (v 3) (v 4))
 |Redex,Old(RadixRAMBranch.New RadixRAMBranch.Leaf)=>Some(fail (v 0)[(v 1)](v 2))
 |Redex,Old(RadixRAMBranch.New(RadixRAMBranch.Fork k))=>Some(require_app k (v 0) (v 1) (v 2) (v 3) (v 4))
 |Function,Old(RadixRAMBranch.New RadixRAMBranch.Leaf)=>Some(fail (v 0)[(v 1);(v 2)](v 3))
 |Function,Old(RadixRAMBranch.New(RadixRAMBranch.Fork k))=>Some(require_lam k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
 |Contracted,Old(RadixRAMBranch.Old(RadixRAMContract.New(RadixRAMContract.Checked b)))=>Some(done_ b(v 0)(v 1))
 |Src,Old(RadixRAMBranch.New RadixRAMBranch.Leaf)=>Some(fail (v 0)[(v 1);(v 2)](v 3))
 |Src,Old(RadixRAMBranch.New(RadixRAMBranch.Fork k))=>Some(open_root (v 0) (v 4)(node(New(Dst k))[(v 1);(v 2);(v 3);(v 5)]))
 |Dst k,Old(RadixRAMBranch.New RadixRAMBranch.Leaf)=>Some(fail (v 0)[(v 1);(v 2);(v 3)](v 4))
 |Dst k,Old(RadixRAMBranch.New(RadixRAMBranch.Fork j))=>Some(pair k j (v 0) (v 3) (v 4) (v 1) (v 2) (v 5) (v 6))
 |Side,Old(RadixRAMBranch.New(RadixRAMBranch.Order ord))=>Some(choose ord (v 5) (v 2) (v 1) (v 3) (v 4) (v 0) (v 6))
 |Sibling,Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.New(RadixRAMLiteral.Bit b)))))))))))=>Some(resume b (v 0) (v 1) (v 2) (v 3) (v 4))
 |Trash,New(Done b)=>Some(equation (v 1)(node(drop RadixRAMChild.Discard)[node(New(Freed b))[(v 0);(v 2)]]))
 |Freed b,Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))=>Some(done_ b(v 0)(v 1))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMBranch.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMBranch.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x
 |x:RadixRAMChild.label|-_=>destruct x|x:RadixRAMBranch.control|-_=>destruct x|x:RadixRAMContract.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:RadixRAMLiteral.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
 all:repeat match goal with x:bool|-_=>destruct x|x:Datatypes.comparison|-_=>destruct x|x:ClosedTarget.op|-_=>destruct x end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMBranch.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMBranch.pos pos RadixRAMBranch.aux aux RadixRAMBranch.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMBranch.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.



Lemma ct_rules x y:table(ct x)(ct y)=option_map(place ct)(RadixRAMContract.table x y).
Proof. unfold ct;rewrite inherited,RadixRAMBranch.inherited;destruct(RadixRAMContract.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma cur_rules x y:table(cur x)(cur y)=option_map(place cur)(RadixRAMCursor.table x y).
Proof. unfold cur;rewrite inherited,RadixRAMBranch.cur_rules;destruct(RadixRAMCursor.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma lit_rules x y:table(lit x)(lit y)=option_map(place lit)(RadixRAMLiteral.table x y).
Proof. unfold lit;rewrite cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited;destruct(RadixRAMLiteral.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k := unfold word,RadixRAMBranch.word,RadixRAMContract.word,RadixRAMArithmetic.word,RadixRAMSubstitute.word,RadixRAMPrefix.word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;let IH:=fresh in induction k as[|a k IH];cbn [stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMBranch.word A k))=word k. Proof. word_proof k. Qed.
Lemma cur_word {A D:Set} k(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.word A k))=word k. Proof. word_proof k. Qed.
Lemma ct_word {A D:Set} k(f:A->term label D):sub_term f(rename ct(@RadixRAMContract.word A k))=word k. Proof. word_proof k. Qed.
Lemma lit_word {A D:Set} k(f:A->term label D):sub_term f(rename lit(@RadixRAMLiteral.word A k))=word k. Proof. word_proof k. Qed.
Lemma lift_cur_word {A:Set} k:rename cur(@RadixRAMCursor.word A k)=word k. Proof. word_proof k. Qed.
Lemma cur_value {A D:Set} r(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.val A r))=rename cur(@RadixRAMCursor.val D r).
Proof. destruct r as[[[s a]e]|];[rewrite !RadixRAMCursor.val_view;cbn[rename sub_term map];now rewrite !cur_word,!lift_cur_word|reflexivity]. Qed.
Lemma cur_store {A D:Set} t(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite cur_value.
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.


Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@RadixRAMBranch.store A t))=store t.
Proof. unfold RadixRAMBranch.store;rewrite rename_twice;apply cur_store. Qed.
Lemma ct_store {A D:Set} t(f:A->term label D):sub_term f(rename ct(@RadixRAMContract.store A t))=store t.
Proof. unfold RadixRAMContract.store;rewrite rename_twice;apply cur_store. Qed.
Lemma lit_store {A D:Set} t(f:A->term label D):sub_term f(rename lit(@RadixRAMLiteral.store A t))=store t.
Proof. rewrite <-(@cur_store A D t f);unfold RadixRAMCursor.store,RadixRAMPaths.store;rewrite !rename_twice;reflexivity. Qed.
Definition opened {A:Set} rs t p x(o:term label A):=match RadixRAMBranch.shape x with None=>equation(node(bc RadixRAMBranch.Leaf)[store t])o|Some k=>equation(node(bc(RadixRAMBranch.Fork k))[store t;word(RadixRAMBranch.left_child p);word(RadixRAMBranch.right_child rs p)])o end.
Lemma children {A:Set} w rs t p x(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->placed(map I.decoded rs)(number p)(raw_node x)->
 exists n,W.path pos table(open_root(store t)(word p)o)n n(opened rs t p x o)/\n<=27*w+43.
Proof. intros M U Size L Px;destruct(@RadixRAMBranch.raw_children unit w rs t p x(var tt)M U Size L Px)as[n[P C]];exists n;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMBranch.pos pos RadixRAMBranch.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G.
 unfold RadixRAMBranch.opened in G;destruct(RadixRAMBranch.shape x)eqn:Sh;unfold opened;rewrite Sh;
 cbn[RadixRAMBranch.open_root graft place rename sub_graph sub_term map]in G;now rewrite !sub_store,!sub_word in G. Qed.
Lemma bounds_order {A:Set} x y(o:term label A):length x=length y->exists n,W.path pos table(ordered(word x)(word y)o)n n(equation(node(bc(RadixRAMBranch.Order(number x?=number y)))[word x;word y])o)/\n<=4*length x+5.
Proof. intro L;destruct(@RadixRAMBranch.compare_words unit x y(var tt)L)as[n[P C]];exists n;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMBranch.pos pos RadixRAMBranch.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G.
 cbn[RadixRAMBranch.ordered graft place rename sub_graph sub_term map]in G;now rewrite !sub_word in G. Qed.
Lemma literal {A:Set} w rs t p q x y(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->
 placed(map I.decoded rs)(number p)(raw_node x)->placed(map I.decoded rs)(number q)(raw_node y)->
 exists b d,W.path pos table(compare_at(store t)(word p)(word q)o)d d(equation(node(lit(RadixRAMLiteral.New(RadixRAMLiteral.Bit b)))[store t])o)/\
 (b=true<->x=y)/\d<=(nodes(raw_node y)+1)*(76*w+130).
Proof. intros M U S0 L K Px Py;destruct(@RadixRAMLiteral.raw_comparison unit w rs t p q x y(var tt) M U S0 L K Px Py)as[b[n[P C]]];exists b,n;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ lit(fun _:unit=>o)RadixRAMLiteral.pos pos RadixRAMLiteral.table table(fun _=>eq_refl)lit_rules _ _ _ _ P)as G.
 cbn[RadixRAMLiteral.compare_at RadixRAMLiteral.result graft place rename sub_graph sub_term map]in G;now rewrite !lit_word,!lit_store in G. Qed.
Lemma substitute {A:Set} w rs t p q k b v x(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->length k=w->
 placed(map I.decoded rs)(number p)(raw_node b)->placed(map I.decoded rs)(number q)(raw_node v)->placed(map I.decoded rs)(number k)(raw_node x)->
 exists y n,W.path pos table(contraction(store t)(word p)(word q)(word k)o)n n(equation(node(ct(RadixRAMContract.New(RadixRAMContract.Checked y)))[store t])o)/\
 (y=true<->ClosedTarget.substitute 0 v b=x)/\n<=(nodes(raw_node b)+nodes(raw_node v)+nodes(raw_node x)+4)*(90*w+165).
Proof. intros M U S0 L K G Px Py Pz;destruct(@RadixRAMContract.raw_contraction unit w rs t p q k b v x(var tt)M U S0 L K G Px Py Pz)as[y[n[P C]]];exists y,n;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ ct(fun _:unit=>o)RadixRAMContract.pos pos RadixRAMContract.table table(fun _=>eq_refl)ct_rules _ _ _ _ P)as H.
 cbn[RadixRAMContract.run RadixRAMContract.out graft place rename sub_graph sub_term map]in H;now rewrite !ct_word,!ct_store in H. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(drop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMBranch.erase unit k(var tt))as P;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMBranch.pos pos RadixRAMBranch.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !sub_word in G. Qed.
Lemma reclaim {A:Set} w xs b(m o:term label A):Forall(fun x=>length x=w)xs->
 exists n,W.path pos table(done_ b m(trash(map word xs)o))n n(done_ b m o)/\n<=length xs*(w+3).
Proof. intro H;induction H as[|x xs L F [n[P C]]];[exists 0;split;[constructor|cbn;lia]|].
 exists(1+((1+length x)+(1+n)));split;[|cbn[length];nia]. eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|exact P]. Qed.
Definition for_op x:=match x with ClosedTarget.node ClosedTarget.app_tag (ClosedTarget.node ClosedTarget.lam_tag _ b) v=>Some(b,v)|_=>None end.
Definition root_ok s u:=match for_op s with Some(b,v)=>ClosedTarget.substitute 0 v b=u|_=>False end.
Lemma root_spec s u:fst(MarkedCursor.check_mark(MarkedCursor.build s)0 u)=true<->root_ok s u.
Proof. destruct s as[a|a|a|k l r];try (cbn;intuition discriminate);destruct k;try (cbn;intuition discriminate).
 cbn[MarkedCursor.check_mark MarkedCursor.build];rewrite !(proj1(MarkedCursor.build_info _));destruct l as[a|a|a|k l b];try (cbn;intuition discriminate);destruct k;cbn[root_ok for_op];try (cbn;intuition discriminate).
 exact(proj1(MarkedCursor.test_job_spec (replacing r 0 b) u)). Qed.
Local Ltac widths:=repeat constructor;assumption.
Lemma raw_weight x:nodes(raw_node x)=ClosedTarget.size x.
Proof. induction x;cbn[raw_node nodes ClosedTarget.size];try reflexivity;destruct o;cbn[raw_node nodes];congruence. Qed.
Lemma redex_at {A:Set} w rs t p q x y(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->
 placed(map I.decoded rs)(number p)(raw_node x)->placed(map I.decoded rs)(number q)(raw_node y)->
 exists b n,W.path pos table(open_root(store t)(word p)(node(New Redex)[word q;o]))n n(done_ b(store t)o)/\(b=true<->root_ok x y)/\
 n<=(ClosedTarget.size x+ClosedTarget.size y+1)*(200*w+400).
Proof.
 intros M U Size Lp Lq Px Py;destruct(@children A w rs t p x(node(New Redex)[word q;o])M U Size Lp Px)as[n[P C]].
 destruct x as[z|z|z|k f a].
 1-3:destruct(@reclaim A w[q]false(store t)o ltac:(widths))as[h[H Bound]];exists false,(n+(1+h));split;[eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|exact H]|split;[cbn;intuition discriminate|cbn[length ClosedTarget.size]in *;lia]].
 destruct(@RadixRAMBranch.children_fields w rs p k f a U Size Lp Px)as[L[R[NL[NR[Pl Pr]]]]];set(l:=RadixRAMBranch.left_child p)in *;set(r:=RadixRAMBranch.right_child rs p)in *.
 destruct k.
 1-2:destruct(@reclaim A w[l;r;q]false(store t)o ltac:(widths))as[h[H Bound]];exists false,(n+(1+h));split;[eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|exact H]|split;[cbn;intuition discriminate|cbn[length ClosedTarget.size]in *;lia]].
 destruct(@children A w rs t l f(node(New Function)[word r;word q;o])M U Size L Pl)as[u[Q Cost]];destruct f as[z|z|z|k u1 v].
 1-3:destruct(@reclaim A w[r;q]false(store t)o ltac:(widths))as[h[H Bound]];exists false,(n+(1+(u+(1+h))));split;
 [eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|];eapply W.link;[apply W.one,W.firing;reflexivity|exact H]|split;[cbn;intuition discriminate|cbn[length ClosedTarget.size]in *;lia]].
 destruct(@RadixRAMBranch.children_fields w rs l k u1 v U Size L Pl)as[L1[R1[N1[N2[P1 P2]]]]];set(l1:=RadixRAMBranch.left_child l)in *;set(r1:=RadixRAMBranch.right_child rs l)in *.
 destruct k.
 1,3:destruct(@reclaim A w[l1;r1;r;q]false(store t)o ltac:(widths))as[h[H Bound]];exists false,(n+(1+(u+(1+h))));split;
 [eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|];eapply W.link;[apply W.one,W.firing;reflexivity|exact H]|split;[cbn;intuition discriminate|cbn[length ClosedTarget.size]in *;lia]].
 destruct(@substitute A w rs t r1 r q v a y(node(New Contracted)[trash[word l1]o])M U Size R1 R Lq P2 Pr Py)as[yes[j[J[Law Bound]]]].
 destruct(@reclaim A w[l1]yes(store t)o ltac:(widths))as[h[H Cleanup]];exists yes,(n+(1+(u+(1+(j+(1+h))))));split.
 - eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact J|];eapply W.link;[apply W.one,W.firing;reflexivity|exact H].
 - split;[exact Law|rewrite !raw_weight in Bound;cbn[length ClosedTarget.size]in Cleanup|-*;lia]. Qed.
Definition child_ok x n y:=fst(MarkedCursor.check_mark(MarkedCursor.build x)n y).
Lemma leaf_step s:RadixRAMBranch.shape s=None->forall mark t,child_ok s mark t=false.
Proof. destruct s;intros;try reflexivity;discriminate. Qed.
Lemma step_rule k a b n t:child_ok(ClosedTarget.node k a b)(S n)t=
 match t with ClosedTarget.node j c d=>if ClosedTarget.op_eq k j then
 if n<?ClosedTarget.size a then (if ClosedTarget.tree_eq b d then true else false)&&child_ok a n c
 else (if ClosedTarget.tree_eq a c then true else false)&&child_ok b(n-ClosedTarget.size a)d else false|_=>false end.
Proof. destruct t as[z|z|z|j c d];try reflexivity;unfold child_ok;cbn[MarkedCursor.check_mark MarkedCursor.build];destruct(ClosedTarget.op_eq k j);[|reflexivity].
 unfold MarkedCursor.descend_mark;rewrite !(proj1(MarkedCursor.build_info _)),(proj2(MarkedCursor.build_info _));destruct(n<?ClosedTarget.size a);
 cbn[MarkedCursor.join_test fst];f_equal;apply Bool.eq_true_iff_eq;rewrite (proj1(MarkedCursor.test_job_spec _ _));cbn[interpretation];destruct(ClosedTarget.tree_eq _ _);intuition congruence. Qed.
Definition budget w s u:=(ClosedTarget.size s+ClosedTarget.size u+1)*(500*w+1000).
Definition eqtree s u:=if ClosedTarget.tree_eq s u then true else false.
Lemma sibling {A:Set} w rs t x y g p q s u yes K(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 length x=w->length y=w->length g=w->length p=w->length q=w->placed(map I.decoded rs)(number x)(raw_node s)->placed(map I.decoded rs)(number y)(raw_node u)->
 (exists h,W.path pos table(walk(store t)(word g)(word p)(word q)o)h h(done_ yes(store t)o)/\h<=K)->
 exists n,W.path pos table(compare_at(store t)(word x)(word y)(node(New Sibling)[word g;word p;word q;o]))n n(done_(eqtree s u&&yes)(store t)o)/\
 n<=(ClosedTarget.size u+1)*(76*w+130)+K+3*w+10.
Proof. intros M U Size X Y G P Q Px Py [h[H Bound]];destruct(@literal A w rs t x y s u(node(New Sibling)[word g;word p;word q;o]) M U Size X Y Px Py)as[b[j[J[Law C]]]];rewrite raw_weight in C.
 unfold eqtree;destruct(ClosedTarget.tree_eq s u)as[E|E];destruct b;try (exfalso;intuition discriminate).
 - exists(j+(1+h));split;[eapply W.link;[exact J|];eapply W.link;[apply W.one,W.firing;reflexivity|exact H]|lia].
 - destruct(@reclaim A w[g;p;q]false(store t)o ltac:(widths))as[f[F C1]];exists(j+(1+f));split;[eapply W.link;[exact J|];eapply W.link;[apply W.one,W.firing;reflexivity|exact F]|cbn[length]in C1;lia]. Qed.
Lemma positioned {A:Set} w rs t p q g x y(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->length g=w->
 placed(map I.decoded rs)(number p)(raw_node x)->placed(map I.decoded rs)(number q)(raw_node y)->number p<=number g->
 (number p<number g->exists j,W.path pos table(open_root(store t)(word p)(node(New Src)[word g;word q;o]))j j(done_(child_ok x(number g-number p)y)(store t)o)/\j+4*w+6<=budget w x y)->
 exists n,W.path pos table(walk(store t)(word g)(word p)(word q)o)n n(done_(child_ok x(number g-number p)y)(store t)o)/\n<=budget w x y.
Proof.
 intros M U Size P Q G Px Py GT Later;destruct(@bounds_order A g p(node(New Position)[store t;word q;o])ltac:(lia))as[n[B C]].
 destruct(Nat.compare_spec(number g)(number p))as[E|E|E];[|lia|].
 - rewrite E,Nat.sub_diag;destruct(@redex_at A w rs t p q x y(trash[word g]o)M U Size P Q Px Py)as[yes[j[J[Law C1]]]].
   assert(Same:yes=child_ok x 0 y)by(apply Bool.eq_true_iff_eq;unfold child_ok;rewrite root_spec;exact Law);subst yes.
   destruct(@reclaim A w[g](child_ok x 0 y)(store t)o ltac:(widths))as[h[H Bound]];exists(n+(1+(j+h)));split.
   + eapply W.link;[exact B|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact J|exact H].
   + unfold budget;cbn[length]in Bound;lia.
 - destruct(Later E)as[j[J C1]];exists(n+(1+j));split;[eapply W.link;[exact B|];eapply W.link;[apply W.one,W.firing;reflexivity|exact J]|lia]. Qed.
Lemma fail_leaf {A:Set} w rs t p q g x y(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->length g=w->
 placed(map I.decoded rs)(number p)(raw_node x)->RadixRAMBranch.shape x=None->
 exists j,W.path pos table(open_root(store t)(word p)(node(New Src)[word g;word q;o]))j j(done_(child_ok x(number g-number p)y)(store t)o)/\j+4*w+6<=budget w x y.
Proof. intros M U Size P Q G Px Sh;destruct(@children A w rs t p x(node(New Src)[word g;word q;o])M U Size P Px)as[n[B C]];unfold opened in B;rewrite Sh in B.
 destruct(@reclaim A w[g;q]false(store t)o ltac:(widths))as[h[H C1]];rewrite (leaf_step x Sh);exists(n+(1+h));split;[eapply W.link;[exact B|];eapply W.link;[apply W.one,W.firing;reflexivity|exact H]|unfold budget;cbn[length]in C1;lia]. Qed.
Lemma pair_hit {A:Set} k j(m a b c d g o:term label A):W.path pos table(equation(node(bc(RadixRAMBranch.Fork j))[m;c;d])(node(New(Dst k))[a;b;g;o]))1 1(pair k j m a b c d g o).
Proof. apply W.one,W.firing;destruct k,j;reflexivity. Qed.
Lemma side_hit {A:Set} ord(m a b c d g o:term label A):W.path pos table(equation(node(bc(RadixRAMBranch.Order ord))[g;b])(node(New Side)[a;c;d;m;o]))1 1(choose ord m a b c d g o).
Proof. apply W.one,W.firing;destruct ord;reflexivity. Qed.
Theorem seek {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 forall x p q g y(o:term label A),length p=w->length q=w->length g=w->placed(map I.decoded rs)(number p)(raw_node x)->
 placed(map I.decoded rs)(number q)(raw_node y)->number p<=number g->
 exists n,W.path pos table(walk(store t)(word g)(word p)(word q)o)n n(done_(child_ok x(number g-number p)y)(store t)o)/\n<=budget w x y.
Proof.
 intros M U Size;induction x as[z|z|z|k a IH b JH];intros p q g y o P Q G Px Py GE;eapply positioned;eauto;intro GT.
 1-3:eapply fail_leaf;eauto;reflexivity.
 destruct(@children A w rs t p(ClosedTarget.node k a b)(node(New Src)[word g;word q;o])M U Size P Px)as[n[B C]].
 set(sa:=RadixRAMBranch.left_child p);set(sb:=RadixRAMBranch.right_child rs p).
 destruct(@RadixRAMBranch.children_fields w rs p k a b U Size P Px)as[Wa[Wb[Na[Nb[Pa Pb]]]]];fold sa sb in Wa,Wb,Na,Nb,Pa,Pb;rewrite raw_weight in Nb.
 destruct(@children A w rs t q y(node(New(Dst k))[word sa;word sb;word g;o])M U Size Q Py)as[h[H C1]].
 set(off:=number g-S(number p));assert(D:number g-number p=S off)by(unfold off;lia);rewrite D,step_rule.
 destruct y as[z|z|z|j c d].
 1-3:destruct(@reclaim A w[sa;sb;g]false(store t)o ltac:(widths))as[f[F C2]];exists(n+(1+(h+(1+f))));split;
 [eapply W.link;[exact B|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact H|];eapply W.link;[apply W.one,W.firing;reflexivity|exact F]|unfold budget;cbn[length ClosedTarget.size]in C2|-*;lia].
 set(ta:=RadixRAMBranch.left_child q);set(tb:=RadixRAMBranch.right_child rs q).
 destruct(@RadixRAMBranch.children_fields w rs q j c d U Size Q Py)as[Wc[Wd[Nc[Nd[Pc Pd]]]]];fold ta tb in Wc,Wd,Nc,Nd,Pc,Pd.
 destruct(ClosedTarget.op_eq k j)as[Same|Diff].
 2:{ destruct(@reclaim A w[sa;sb;ta;tb;g]false(store t)o ltac:(widths))as[f[F C2]];exists(n+(1+(h+(1+f))));split;[|unfold budget;cbn[length ClosedTarget.size]in C2|-*;lia].
     eapply W.link;[exact B|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact H|];eapply W.link;[apply pair_hit|];unfold pair;destruct(ClosedTarget.op_eq k j);[congruence|exact F]. }
 subst j;destruct(@bounds_order A g sb(node(New Side)[word sa;word ta;word tb;store t;o])ltac:(lia))as[e[E C2]].
 assert(Start:W.path pos table(open_root(store t)(word p)(node(New Src)[word g;word q;o]))(n+(1+(h+(1+(e+1)))))(n+(1+(h+(1+(e+1)))))
 (choose(number g?=number sb)(store t)(word sa)(word sb)(word ta)(word tb)(word g)o)).
 { eapply W.link;[exact B|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact H|];eapply W.link;[apply pair_hit|];unfold pair;destruct(ClosedTarget.op_eq k k);[|congruence];eapply W.link;[exact E|apply side_hit]. }
 destruct(Nat.ltb_spec off(ClosedTarget.size a))as[Left|Right].
 - assert(K:(number g?=number sb)=Lt)by(apply Nat.compare_lt_iff;unfold off in *;lia);rewrite K in Start.
   destruct(@sibling A w rs t sb tb g sa ta b d(child_ok a(number g-number sa)c)(budget w a c)o M U Size Wb Wd G Wa Wc Pb Pd
     (IH sa ta g c o Wa Wc G Pa Pc ltac:(lia)))as[v[V C3]].
   assert(N:number g-number sa=off)by(unfold off;lia);rewrite N in V;exists((n+(1+(h+(1+(e+1)))))+v);split;[eapply W.link;[exact Start|exact V]|unfold budget in C3|-*;cbn[ClosedTarget.size];lia].
 - assert(K:(number g?=number sb)<>Lt)by(intro K;apply Nat.compare_lt_iff in K;unfold off in *;lia).
   destruct(@sibling A w rs t sa ta g sb tb a c(child_ok b(number g-number sb)d)(budget w b d)o M U Size Wa Wc G Wb Wd Pa Pc
     (JH sb tb g d o Wb Wd G Pb Pd ltac:(unfold off in *;lia)))as[v[V C3]].
   assert(N:number g-number sb=off-ClosedTarget.size a)by(unfold off;lia);rewrite N in V;exists((n+(1+(h+(1+(e+1)))))+v);split;[|unfold budget in C3|-*;cbn[ClosedTarget.size];lia].
   eapply W.link;[exact Start|];destruct(number g?=number sb);try contradiction;exact V. Qed.
Lemma outside x:forall k y,ClosedTarget.size x<=k->child_ok x k y=false.
Proof. induction x as[z|z|z|o a IH b JH];intros k y L;try reflexivity;destruct k as[|k];[cbn[ClosedTarget.size]in L;lia|].
 rewrite step_rule;destruct y as[z|z|z|j c d];try reflexivity;destruct(ClosedTarget.op_eq o j);try reflexivity;cbn[ClosedTarget.size]in L.
 destruct(Nat.ltb_spec k(ClosedTarget.size a));[lia|];rewrite JH by lia;apply andb_false_r. Qed.
Lemma started {A:Set} c ord(m g p k q o:term label A):W.path pos table(equation(node(alu(RadixRAMArithmetic.Returned c ord))[g;p;k])(node(New Initial)[m;q;o]))1 1(initialize c m g p k q o).
Proof. apply W.one,W.firing;destruct c;reflexivity. Qed.
Theorem raw_mark {A:Set} w rs t p k q x y(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 length p=w->length k=w->length q=w->placed(map I.decoded rs)(number p)(raw_node x)->placed(map I.decoded rs)(number q)(raw_node y)->
 exists n,W.path pos table(start(store t)(word p)(word k)(word q)o)n n(done_(fst(MarkedCursor.check_mark(MarkedCursor.build x)(number k)y))(store t)o)/\
 n<=(ClosedTarget.size x+ClosedTarget.size y+1)*(515*w+1030).
Proof.
 intros M U Size P K Q Px Py;change(fst(MarkedCursor.check_mark(MarkedCursor.build x)(number k)y))with(child_ok x(number k)y).
 set(z:=RadixRAMArithmetic.arithmetic RadixRAMArithmetic.Plus p k false Eq);set(g:=RadixRAMArithmetic.digits z).
 pose proof(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Plus p k false Eq ltac:(lia))as[G[Cmp Sum]];fold z in G,Sum;cbn[RadixRAMArithmetic.numerical Nat.b2n]in Sum;fold g in G,Sum.
 pose proof(@RadixRAMBranch.calculate unit RadixRAMArithmetic.Plus p k(var tt)ltac:(lia))as P0.
 set(io:=node(New Initial)[store t;word q;o]);pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>io)RadixRAMBranch.pos pos RadixRAMBranch.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as Run.
 cbn[RadixRAMBranch.calc RadixRAMBranch.returned graft place rename sub_graph sub_term map]in Run;rewrite !sub_word in Run;fold z g in Run.
 destruct(RadixRAMArithmetic.flags z)eqn:Carry;cbn[Nat.b2n]in Sum.
 - pose proof(@located_size _ _ _ Px)as Limit;rewrite length_map,raw_weight in Limit;assert(Out:ClosedTarget.size x<=number k)by(rewrite P in Sum;lia).
   destruct(@reclaim A w[g;p;k;q]false(store t)o ltac:(repeat constructor;lia))as[h[H Bound]];rewrite outside by exact Out;exists((3*length p+2)+(1+h));split;
   [eapply W.link;[exact Run|];eapply W.link;[apply started|exact H]|cbn[length]in Bound;lia].
 - assert(S:number g=number p+number k)by lia;destruct(@seek A w rs t M U Size x p q g y(trash[word k]o)P Q ltac:(lia)Px Py ltac:(lia))as[j[J C]].
   replace(number g-number p)with(number k)in J by lia;destruct(@reclaim A w[k](child_ok x(number k)y)(store t)o ltac:(widths))as[h[H Bound]].
   exists((3*length p+2)+(1+(j+h)));split;[eapply W.link;[exact Run|];eapply W.link;[apply started|];eapply W.link;[exact J|exact H]|unfold budget in C;cbn[length]in Bound;lia]. Qed.
Definition controls:=[Initial;Position;Redex;Function;Src;Side;Sibling;Contracted;Trash;Freed true;Freed false;Done true;Done false]++map Dst RadixRAMBranch.ops.
Definition labels:=map Old RadixRAMBranch.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMBranch.finite_signature|right;apply in_map];destruct c;try destruct k;try destruct b;cbn;tauto. Qed.
Print Assumptions seek.
Print Assumptions raw_mark.
Print Assumptions signature.
Print Assumptions finite_signature.
