From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout
 Intervals Streaming.
From PTSrk.ExplicitPTS.research Require RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive form:Set:=Leaf|App|Bind.
Definition layout_of s:=match S.F.tag_of s with rPi|rLam=>Bind|rApp=>App|_=>Leaf end.
Definition content s a:=match S.scope_tag(s,a)with rSort k=>rank_token k|rGlobal k=>global_token k|rVar k=>index_token k
 |rPi=>binary_token ClosedTarget.prod_tag|rLam=>binary_token ClosedTarget.lam_tag|rApp=>binary_token ClosedTarget.app_tag|_=>rank_token 0 end.
Inductive control:Set:=Empty|Task|Next|Access|Know|Read|Row(s:R.small)|LeafReturn(s:R.small)|Left(s:R.small)|Child(s:R.small)
 |Right(s:R.small)|Depth(s:R.small)|Second(s:R.small)|Raise(s:R.small)|Token(s:R.small)|End
 |Drain|Finish(s:R.small)|ListEnd|ListCons(s:R.small)|Collected.
Inductive label:Set:=Old(s:RadixRAMArithmetic.label)|New(c:control).
Definition paths s:=Old(RadixRAMArithmetic.Old s).
Definition child_l s:=paths(RadixRAMPaths.child_l s).
Definition tr s:=paths(RadixRAMPaths.tr s).
Definition row s:=paths(RadixRAMPaths.row s).
Definition num s:=paths(RadixRAMPaths.num s).
Definition pos k:=match k with Old s=>RadixRAMArithmetic.pos s|New Empty|New Task|New(Token _)|New End|New ListEnd|New(ListCons _)|New Collected=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMArithmetic.aux s|New Empty|New ListEnd=>0|New End|New Drain=>1|New Next|New Collected=>2
 |New Task|New(Finish _)|New(ListCons _)=>3|New Access|New Know|New(Token _)=>4
 |New Read|New(LeafReturn _)|New(Left _)|New(Child _)=>5|New(Right _)=>5|New(Row _)|New(Depth _)=>6
 |New(Second _)=>7|New(Raise _)=>8 end.
Definition word {A:Set} k:=rename paths(@RadixRAMPaths.word A k).
Definition store {A:Set} t:=rename paths(@RadixRAMPaths.store A t).
Definition val {A:Set} r:=rename paths(@RadixRAMPaths.val A r).
Definition saved:=(list bool*list bool)%type.
Fixpoint stack {A:Set}(xs:list saved):term label A:=match xs with []=>node(New Empty)[]|(p,d)::xs=>node(New Task)[word p;word d;stack xs]end.
Definition next {A:Set} t st(o:term label A):=equation st(node(New Next)[t;o]).
Definition returned {A:Set} s t a d st(o:term label A):=equation(node(New(Token s))[t;a;d;st])o.
Definition continued {A:Set} s t a d p dleft q dright rest(o:term label A):=returned s t a d(node(New Task)[p;dleft;node(New Task)[q;dright;rest]])o.
Definition entered {A:Set} s t p a d rest(o:term label A):=match layout_of s with
 |Leaf=>equation p(node(child_l RadixRAMChild.Discard)[node(New(LeafReturn s))[t;a;d;rest;o]])
 |_=>equation p(node(num Bits.Inc)[node(New(Left s))[t;a;d;rest;o]])end.
Definition branch {A:Set} s t a d p dl q dr rest(o:term label A):=match layout_of s with
 |Bind=>equation dr(node(num Bits.Inc)[node(New(Raise s))[t;a;d;p;dl;q;rest;o]])
 |_=>continued s t a d p dl q dr rest o end.
Definition ens {A:Set} t k(o:term label A):=equation(node(child_l RadixRAMChild.State)[t;k])(node(child_l(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[o]).
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Next,New Empty=>Some(equation(node(New End)[(v 0)])(v 1))
 |Next,New Task=>Some(equation (v 0)(node(row Rows.Copy)[node(New Access)[(v 1);(v 2);(v 3);(v 4)]]))
 |Access,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))=>Some(equation (v 4)(node(tr RadixRAMTrie.Read)[(v 0);node(New Know)[(v 1);(v 2);(v 3);(v 5)]]))
 |Know,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))))))=>Some(equation (v 1)(node(New Read)[(v 0);(v 2);(v 3);(v 4);(v 5)]))
 |Read,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))))))=>Some(equation (v 1)(node(child_l RadixRAMChild.Discard)[node(New(Row s))[(v 2);(v 3);(v 0);(v 4);(v 5);(v 6)]]))
 |Row s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))=>Some(entered s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
 |LeafReturn s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))=>Some(returned s (v 0) (v 1) (v 2) (v 3) (v 4))
 |Left s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true)))))))))))))))=>Some(equation (v 0)(node(row Rows.Copy)[node(New(Child s))[(v 1);(v 2);(v 3);(v 4);(v 5)]]))
 |Child s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))=>Some(ens (v 2) (v 0)(node(New(Right s))[(v 1);(v 3);(v 4);(v 5);(v 6)]))
 |Right s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.State)))))=>Some(equation (v 4)(node(row Rows.Copy)[node(New(Depth s))[(v 2);(v 1);(v 0);(v 3);(v 5);(v 6)]]))
 |Depth s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))=>Some(equation (v 1)(node(row Rows.Copy)[node(New(Second s))[(v 4);(v 5);(v 0);(v 2);(v 3);(v 6);(v 7)]]))
 |Second s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))=>Some(branch s (v 2) (v 3) (v 4) (v 5) (v 0) (v 6) (v 1) (v 7) (v 8))
 |Raise s,Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true)))))))))))))))=>Some(continued s (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 0) (v 7) (v 8))
 |Drain,New(Token s)=>Some(next (v 0) (v 3)(node(New Drain)[node(New(Finish s))[(v 1);(v 2);(v 4)]]))
 |Drain,New End=>Some(equation(node(New Collected)[(v 0);node(New ListEnd)[]])(v 1))
 |Finish s,New Collected=>Some(equation(node(New Collected)[(v 0);node(New(ListCons s))[(v 2);(v 3);(v 1)]])(v 4))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMArithmetic.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMArithmetic.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p && negb(pos(New c)) && conserved(free_names g)(seq 0(aux p+aux(New c))) &&bound_ok g && graph_arity aux g &&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x|x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x
 |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x|x:control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x
 |x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMLiteral.control|-_=>destruct x|x:Bits.op|-_=>destruct x end;try reflexivity.
 all:try solve[destruct(layout_of s)eqn:K;unfold tested,fresh_rules,entered,branch;now rewrite K].
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMArithmetic.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMArithmetic.pos pos RadixRAMArithmetic.aux aux RadixRAMArithmetic.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMArithmetic.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.

Lemma path_rules x y:table(paths x)(paths y)=option_map(place paths)(RadixRAMPaths.table x y).
Proof. unfold paths;rewrite inherited,RadixRAMArithmetic.inherited;destruct(RadixRAMPaths.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename paths(@RadixRAMPaths.word A k))=word k.
Proof. unfold word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma val_view {A:Set} s a e:@val A(Some(s,a,e))=node(tr(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val;rewrite RadixRAMPaths.val_view;reflexivity. Qed.
Lemma sub_val {A D:Set} r(f:A->term label D):sub_term f(rename paths(@RadixRAMPaths.val A r))=val r.
Proof. destruct r as[[[s a]e]|];[rewrite RadixRAMPaths.val_view,val_view;cbn[rename sub_term map];rewrite !sub_word|];reflexivity. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename paths(@RadixRAMPaths.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename paths(node(RadixRAMPaths.tr RadixRAMTrie.Tip)[RadixRAMPaths.val(Some(s,a,e))]))=
    rename paths(node(RadixRAMPaths.tr RadixRAMTrie.Tip)[RadixRAMPaths.val(Some(s,a,e))]));cbn[rename sub_term map];rewrite sub_val;reflexivity.
 - change(sub_term f(rename paths(node(RadixRAMPaths.tr RadixRAMTrie.Pair)[RadixRAMPaths.store l;RadixRAMPaths.store r]))=
    rename paths(node(RadixRAMPaths.tr RadixRAMTrie.Pair)[RadixRAMPaths.store l;RadixRAMPaths.store r]));cbn[rename sub_term map];now rewrite L,R'.
Qed.
Local Ltac lift_path o P := let R:=fresh "R" in pose proof(@W.transferred _ _ _ _ paths(fun _:unit=>o)RadixRAMPaths.pos pos RadixRAMPaths.table table(fun _=>eq_refl)path_rules _ _ _ _ P)as R;
 cbn[RadixRAMPaths.ens graft place rename sub_graph sub_term map]in R;rewrite ?sub_word,?sub_store,?sub_val in R;exact R.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)
 (equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMPaths.copy unit k(var tt))as P;lift_path o P. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(child_l RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)
 (equation(node(child_l RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMPaths.erase unit bs(var tt))as P;lift_path o P. Qed.
Lemma inc {A:Set} k(o:term label A):exists d,W.path pos table(equation(word k)(node(num Bits.Inc)[o]))d d(equation(node(num(Bits.Return true))[word(increment k)])o)/\d<=2*length k+1.
Proof. destruct(@RadixRAMPaths.inc unit k(var tt))as[d[P C]];exists d;split;[lift_path o P|assumption]. Qed.
Lemma fetch_end {A:Set} w rs t k(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(ens(store t)(word k)o)d d(equation(node(child_l RadixRAMChild.State)[store t;word(RadixRAMChild.end_word rs k)])o)/\d<=11*w+17.
Proof. intros M U L;destruct(@RadixRAMPaths.fetch_end unit w rs t k(var tt) M U L)as[d[P C]];exists d;split;[lift_path o P|assumption]. Qed.
Lemma read_at {A:Set} w k t rs(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(store t)(node(tr RadixRAMTrie.Read)[word k;o]))d d
 (equation(node(tr RadixRAMTrie.Reply)[store t;val(nth_error rs(number k))])o)/\d<=7*w+8.
Proof. intros M U L;destruct(@RadixRAMPaths.read_at unit w k t rs(var tt) M U L)as[d[P C]];exists d;split;[lift_path o P|assumption]. Qed.
Lemma enter_row {A:Set} s(t p a d rest o:term label A):W.path pos table(equation(node(child_l RadixRAMChild.Gone)[])(node(New(Row s))[t;p;a;d;rest;o]))1 1(entered s t p a d rest o).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(child_l RadixRAMChild.Gone)[])[t;p;a;d;rest;o])
  (entered s(var 0)(var 1)(var 2)(var 3)(var 4)(var 5)))=Some(entered s t p a d rest o));unfold entered;destruct(layout_of s);reflexivity. Qed.
Lemma read_root {A:Set} w rs t p d rest s a e(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->length e=w->
 nth_error rs(number p)=Some(s,a,e)->exists n,W.path pos table(next(store t)(stack((p,d)::rest))o)n n(entered s(store t)(word p)(word a)(word d)(stack rest)o)/\n<=10*w+16.
Proof. intros M U P E At;destruct(@read_at A w p t rs(node(New Know)[word p;word d;stack rest;o]) M U P)as[n[G C]];rewrite At,val_view in G.
 exists(1+((1+2*length p)+(1+(n+(1+(1+((1+length e)+1)))))));split;[|lia].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|].
 do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|apply enter_row]. Qed.
Lemma leaf {A:Set} s t p a d rest(o:term label A):layout_of s=Leaf->W.path pos table(entered s t(word p)a d rest o)((1+length p)+1)((1+length p)+1)(returned s t a d rest o).
Proof. intro F;unfold entered;rewrite F;eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]. Qed.
Definition depth_right s ds:=match layout_of s with Bind=>increment ds|_=>ds end.
Lemma branch_hit {A:Set} s(t a d p dl q dr rest o:term label A):W.path pos table
 (equation(node(row Rows.Copied)[dl;dr])(node(New(Second s))[t;a;d;p;q;rest;o]))1 1(branch s t a d p dl q dr rest o).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(row Rows.Copied)[dl;dr])[dl;dr;t;a;d;p;q;rest;o])
 (branch s(var 2)(var 3)(var 4)(var 5)(var 0)(var 6)(var 1)(var 7)(var 8)))=Some(branch s t a d p dl q dr rest o));unfold branch;destruct(layout_of s);reflexivity. Qed.
Lemma finish_branch {A:Set} s t a d p q rest(o:term label A):exists f,W.path pos table(branch s t a(word d)p(word d)q(word d)rest o)f f
 (continued s t a(word d)p(word d)q(word(depth_right s d))rest o)/\f<=2*length d+2.
Proof. unfold branch,depth_right;destruct(layout_of s);try solve[exists 0;split;[constructor|lia]].
 destruct(@inc A d(node(New(Raise s))[t;a;word d;p;word d;q;rest;o]))as[f[G C]];exists(f+1);split;[eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|lia]. Qed.
Lemma fork {A:Set} w rs t s p a d rest(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->length d=w->
 length(increment p)=w->layout_of s<>Leaf->let l:=increment p in let r:=RadixRAMChild.end_word rs l in
 exists f,W.path pos table(entered s(store t)(word p)a(word d)rest o)f f(continued s(store t)a(word d)(word l)(word d)(word r)(word(depth_right s d))rest o)/\f<=24*w+35.
Proof.
 intros M U P D L Mode l r;destruct(@inc A p(node(New(Left s))[store t;a;word d;rest;o]))as[b[B0 C0]];fold l in B0.
 destruct(@fetch_end A w rs t l(node(New(Right s))[word l;a;word d;rest;o]) M U L)as[e[End C1]];fold r in End.
 destruct(@finish_branch A s(store t)a d(word l)(word r)rest o)as[f[Finish C2]].
 exists(b+(1+((1+2*length l)+(1+(e+(1+((1+2*length d)+(1+((1+2*length d)+(1+f))))))))));split;[|unfold l;lia].
 unfold entered;destruct(layout_of s)eqn:Kind;[congruence| |].
 all:eapply W.link;[exact B0|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact End|].
 all:eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply branch_hit|exact Finish].
Qed.
Definition category t:=match t with rPi|rLam=>Bind|rApp=>App|_=>Leaf end.
Lemma class_read s a:layout_of s=category(S.scope_tag(s,a)).
Proof. unfold layout_of,category,S.scope_tag;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);reflexivity. Qed.
Definition root_token x:=match x with ClosedTarget.rank r=>rank_token r|ClosedTarget.symbol i=>global_token i
 |ClosedTarget.index i=>index_token i|ClosedTarget.node o _ _=>binary_token o end.
Lemma token_read s a x:S.scope_tag(s,a)=top(raw_node x)->content s a=root_token x.
Proof. unfold content;intro H;rewrite H;destruct x;try destruct o;reflexivity. Qed.
Definition sons d x:=match x with ClosedTarget.node o a b=>[(d,a);(ClosedTarget.under o d,b)]|_=>[]end.
Definition valid w rs(j:saved)(x:nat*ClosedTarget.tree):=length(fst j)=w/\length(snd j)=w/\number(snd j)=fst x/\
 placed(map I.decoded rs)(number(fst j))(raw_node(snd x))/\ fst x+nodes(raw_node(snd x))<2^w.
Definition tokens xs:=flat_map(fun x=>Streaming.annotate(fst x)(snd x))xs.
Lemma unfold_token k x:Streaming.annotate k x=(root_token x,k)::tokens(sons k x).
Proof. destruct x;cbn[root_token sons tokens flat_map fst snd Streaming.annotate List.app];now rewrite ?app_nil_r. Qed.
Theorem pull {A:Set} w rs t p d dep x extra(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 valid w rs(p,d)(dep,x)->exists s a new n,
 W.path pos table(next(store t)(stack((p,d)::extra))o)n n(returned s(store t)(word a)(word d)(stack(new++extra))o)/\
 content s a=root_token x/\length a=w/\Forall2(valid w rs)new(sons dep x)/\n<=36*w+55.
Proof.
 intros M U Size[Lp[Ld[N[Here Bound]]]];cbn[fst snd]in N,Here,Lp,Ld,Bound.
 destruct(@RadixRAMPaths.row_head w rs(number p)(raw_node x)U Here)as[s[a[e[At[Tag[La E]]]]]].
 pose proof(@token_read s a x Tag)as Tok;pose proof(@class_read s a)as Kind;rewrite Tag in Kind.
 destruct(@read_root A w rs t p d extra s a e o M U Lp E At)as[n[Start C]].
 destruct x as[z|z|z|op left right].
 1-3:exists s,a,[],(n+((1+length p)+1));split;[eapply W.link;[exact Start|apply leaf;exact Kind]|split;[exact Tok|split;[exact La|split;[constructor|lia]]]].
 set(l:=increment p);set(r:=RadixRAMChild.end_word rs l).
 pose proof(@located_child _ _ _ 0(raw_node left) Here ltac:(destruct op;reflexivity))as HL.
 pose proof(@located_child _ _ _ 1(raw_node right) Here ltac:(destruct op;reflexivity))as HR.
 change(placed(map I.decoded rs)(S(number p))(raw_node left))in HL;change(placed(map I.decoded rs)(ends(map I.decoded rs)(S(number p)))(raw_node right))in HR.
 assert(Vl:number l=S(number p))by(apply increment_value);rewrite <-Vl in HL,HR.
 pose proof(@located_size _ _ _ HL)as Lim;rewrite length_map in Lim;assert(Ll:length l=w)by(apply RadixRAMPaths.inc_width;lia).
 assert(Vr:number r=ends(map I.decoded rs)(number l))by(apply RadixRAMChild.end_exact);rewrite <-Vr in HR.
 assert(Lr:length r=w)by(apply RadixRAMChild.end_width;auto).
 assert(Mode:layout_of s<>Leaf)by(destruct op;cbn[raw_node top category]in Kind;congruence).
 destruct(@fork A w rs t s p(word a)d(stack extra)o M U Lp Ld Ll Mode)as[f[Gen Cost]];fold l r in Gen.
 exists s,a,[(l,d);(r,depth_right s d)],(n+f);split;[eapply W.link;[exact Start|exact Gen]|split;[exact Tok|split;[exact La|split;[|lia]]]].
 assert(B:dep+S(nodes(raw_node left)+nodes(raw_node right))<2^w)by(destruct op;exact Bound).
 constructor;[unfold valid;cbn[fst snd];repeat apply conj;auto;lia|constructor;[|constructor]].
 unfold valid,depth_right;cbn[fst snd];destruct op;cbn[raw_node top category]in Kind;rewrite Kind;cbn[ClosedTarget.under];rewrite ?increment_value;repeat apply conj;auto;try lia;
 apply RadixRAMPaths.inc_width;lia.
Qed.
Fixpoint entries {A:Set}(xs:list I.entry):term label A:=match xs with []=>node(New ListEnd)[]|((s,a),d)::ys=>node(New(ListCons s))[word a;word d;entries ys]end.
Definition observe(r:I.entry):Streaming.cell:=let '(s,a,d):=r in(content s a,number d).
Definition collected {A:Set} t xs(o:term label A):=equation(node(New Collected)[t;entries xs])o.
Lemma drain {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 forall fuel js specs(o:term label A),Forall2(valid w rs)js specs->length(tokens specs)=fuel->
 exists ys n,W.path pos table(next(store t)(stack js)(node(New Drain)[o]))n n(collected(store t)ys o)/\
 map observe ys=tokens specs/\Forall(I.uniform w)ys/\n<=(fuel+1)*(36*w+58).
Proof.
 intros M U Size fuel;induction fuel as[|fuel IH];intros js specs o V Len;inversion V as[|[p d][dep x]st ls Good Later];subst js specs.
 1,3: exists[],2;split;[eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]|split;[reflexivity|split;[constructor|nia]]].
 all:change(tokens((dep,x)::ls))with(Streaming.annotate dep x++tokens ls)in Len;rewrite unfold_token in Len.
 { discriminate. }
 destruct(@pull A w rs t p d dep x st(node(New Drain)[o]) M U Size Good)as[s[a[new[z[P[Tk[La[Children C]]]]]]]].
 assert(B:Forall2(valid w rs)(new++st)(sons dep x++ls))by(now apply Forall2_app).
 assert(Count:length(tokens(sons dep x++ls))=fuel)by(unfold tokens;rewrite flat_map_app;now injection Len).
 destruct(IH(new++st)(sons dep x++ls)(node(New(Finish s))[word a;word d;o]) B Count)as[ys[n[Read[Text[Bound K]]]]].
 exists(((s,a),d)::ys),(z+(1+(n+1)));split.
 - eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Read|apply W.one,W.firing;reflexivity].
 - destruct Good as[_[Ld[Nd _]]];cbn[fst snd]in Ld,Nd;split.
   + cbn[map observe tokens flat_map fst snd];rewrite Tk,Nd,unfold_token,Text;unfold tokens;now rewrite flat_map_app.
   + split;[constructor;[split;auto|exact Bound]|cbn[Nat.add Nat.mul];nia].
Qed.
Theorem raw_annotated {A:Set} w rs t p d x(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length d=w->
 placed(map I.decoded rs)(number p)(raw_node x)->number d+nodes(raw_node x)<2^w->
 exists ys n,W.path pos table(next(store t)(stack[(p,d)])(node(New Drain)[o]))n n(collected(store t)ys o)/\
 map observe ys=Streaming.annotate(number d)x/\Forall(I.uniform w)ys/\n<=(nodes(raw_node x)+1)*(36*w+58).
Proof. intros M U Size Lp D P B;assert(V:Forall2(valid w rs)[(p,d)][(number d,x)])by(constructor;[unfold valid;cbn[fst snd];auto|constructor]).
 assert(N:forall y k,length(Streaming.annotate k y)=nodes(raw_node y)).
 { induction y;intros;cbn[Streaming.annotate length raw_node nodes];try reflexivity;destruct o0;cbn[raw_node nodes];now rewrite length_app,IHy1,IHy2. }
 destruct(@drain A w rs t M U Size(nodes(raw_node x))[(p,d)][(number d,x)]o V ltac:(cbn[tokens flat_map fst snd];rewrite app_nil_r;apply N))as[ys[n[P'[Law[W C]]]]].
 exists ys,n;split;[exact P'|split;[cbn[tokens flat_map fst snd]in Law;now rewrite app_nil_r in Law|auto]].
Qed.
Definition controls:=[Empty;Task;Next;Access;Know;Read;End;Drain;ListEnd;Collected]++
 flat_map(fun s=>[Row s;LeafReturn s;Left s;Child s;Right s;Depth s;Second s;Raise s;Token s;Finish s;ListCons s])R.smalls.
Definition labels:=map Old RadixRAMArithmetic.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMArithmetic.finite_signature|right;apply in_map];unfold controls;
 apply in_or_app;destruct c;try solve[left;cbn;tauto]. all:right;apply in_flat_map;exists s;split;[apply R.all_small|cbn;tauto]. Qed.
Print Assumptions pull.
Print Assumptions raw_annotated.
Print Assumptions finite_signature.
Print Assumptions signature.
