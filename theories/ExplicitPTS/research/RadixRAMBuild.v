From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMTrie RadixBackendStream RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Import RadixRAMTrie RadixRAMTrie.I.

(** The zero-filled address is derived from the first row's physical
    exclusive-end word. Each insertion consumes one copy of the current
    address; the second copy advances to the following source position. *)
Inductive control:Set:=Open|Init(mode:bool)|Zero|Back(d:bool)|Zeroed|First(mode:bool)(id:R.small)|Loop|Put(id:R.small)
 |Keep|Ensure|Advance|Finish(mode:bool)|Built|Directory(mode:bool).
Inductive label:Set:=Old(s:RadixRAMTrie.label)|New(c:control).
Definition ind s:=Old(RadixRAMTrie.Old s).
Definition hd h:=ind(I.hd h).
Definition bits s:=ind(I.bits s).
Definition rowop s:=ind(I.rowop s).
Definition tr s:=Old(RadixRAMTrie.New s).
Definition pos k:=match k with Old s=>RadixRAMTrie.pos s|New Built|New Zeroed|New(Directory _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMTrie.aux s|New Open|New Zero|New(Back _)=>1|New(Init _)|New( Finish _)|New Built|New Zeroed=>2
 |New(First _ _)|New Ensure=>4|New(Put _)=>5|_=>3 end.
Definition word {A:Set} bs:=@datum label hd A (fun _=>node(hd E)[]) (stream bs).
Definition value {A:Set}(p:option I.entry):=@rename _ _ Old A (RadixRAMTrie.value p).
Definition store {A:Set} t:=@rename _ _ Old A(RadixRAMTrie.store t).
Definition rows {A:Set} rs:=@rename _ _ ind A(I.rows rs).
Definition loop {A:Set} rs p t(o:term label A):=equation rs(node(New Loop)[p;t;o]).
Definition zeroed {A:Set} orig z(o:term label A):=equation(node(New Zeroed)[orig;z])o.
Definition built {A:Set} t p(o:term label A):=equation(node(New Built)[t;p])o.
Definition writing {A:Set} t p v(o:term label A):=equation t(node(tr RadixRAMTrie.Put)[p;v;o]).
Definition table x y:option(graph label nat):=let v:=@var label nat in match x,y with
 |Old a,Old b=>option_map(place Old)(RadixRAMTrie.table a b)
 |Old(RadixRAMTrie.Old(I.New(I.Indexed m))),New Open=>Some(equation(v 0)(node(New(Init m))[v 1;v 2]))
 |Old(RadixRAMTrie.Old j),New Open=>match RadixBackendStream.head_at j with Some E=>Some(equation(node(hd E)[])(v 0))|_=>None end
 |Old(RadixRAMTrie.Old(I.New(I.Row s))),New(Init m)=>Some(equation(v 1)(node(New Zero)[node(New(First m s))[v 0;v 2;v 3;v 4]]))
 |Old(RadixRAMTrie.Old j),New Zero=>match RadixBackendStream.head_at j with
  |Some E=>Some(zeroed(node(hd E)[])(node(hd E)[])(v 0))
  |Some(Digit b)=>Some(equation(v 0)(node(New Zero)[node(New(Back b))[v 1]]))|_=>None end
 |New Zeroed,New(Back b)=>Some(zeroed(node(hd(Digit b))[v 0])(node(hd(Digit false))[v 1])(v 2))
 |New Zeroed,New(First mode s)=>Some(loop(node(ind(I.New(I.Row s)))[v 2;v 0;v 3])(v 1)(node(tr RadixRAMTrie.Nil)[])(node(New(Finish mode))[v 4;v 5]))
 |Old(RadixRAMTrie.Old(I.New(I.Row s))),New Loop=>Some(equation(v 3)(node(rowop Rows.Copy)[node(New(Put s))[v 0;v 1;v 2;v 4;v 5]]))
 |Old(RadixRAMTrie.Old(I.Old(X.Old(I.B.Old(I.T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))),New(Put s)=>
   Some(writing(v 5)(v 0)(node(tr(RadixRAMTrie.Value s))[v 2;v 3])(node(New Keep)[v 1;v 4;v 6]))
 |Old(RadixRAMTrie.New RadixRAMTrie.Reply),New Keep=>Some(equation(v 1)(node(New Ensure)[v 0;v 2;v 3;v 4]))
 |Old(RadixRAMTrie.New RadixRAMTrie.None_),New Ensure=>Some(equation(v 1)(node(bits Bits.Inc)[node(New Advance)[v 0;v 2;v 3]]))
 |Old(RadixRAMTrie.Old(I.Old(X.Old(I.B.Old(I.T.Old(S.Old(S.F.Old(Bits.New(Bits.Return _))))))))),New Advance=>Some(loop(v 2)(v 0)(v 1)(v 3))
 |Old(RadixRAMTrie.Old(I.New I.Nil)),New Loop=>Some(built(v 1)(v 0)(v 2))
 |New Built,New(Finish mode)=>Some(equation(node(New(Directory mode))[v 0;v 1;v 2])(v 3))
 |_,_=>None end.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(RadixRAMTrie.table x y).
Proof. destruct x as [[[[[[[[[x|x]|x]|x]|x]|x]|x]|x]|x]|x];destruct x;try destruct h;reflexivity. Qed.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&bound_ok g && graph_arity aux g &&(size g<=?8)end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as[p|p],n as[n|n];try reflexivity.
 all:repeat match goal with |x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:I.B.label|-_=>destruct x|x:I.T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x
 |x:R.symbol|-_=>destruct x|x:head|-_=>destruct x|x:Rows.local|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x
 |x:I.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g Q;pose proof(local_rows p n)as H;destruct p as[p|p],n as[n|n].
 { rewrite inherited in Q;destruct(RadixRAMTrie.table p n)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   apply (embedded Old RadixRAMTrie.pos pos RadixRAMTrie.aux aux RadixRAMTrie.table 12 p n z (fun _=>eq_refl)(fun _=>eq_refl)RadixRAMTrie.signature R0). }
 all:cbn [tested] in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma zeros {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(New Zero)[o]))(1+2*length bs)(1+2*length bs)
 (zeroed(word bs)(word(repeat false(length bs)))o).
Proof. revert o;induction bs as[|b bs IH];intro o;[apply W.one,W.firing;reflexivity|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn[length];lia).
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply(IH(node(New(Back b))[o]))|apply W.one,W.firing;reflexivity]. Qed.
Lemma sub_word {A D:Set} bs(f:A->term label D):sub_term f(rename Old(@RadixRAMTrie.word A bs))=word bs.
Proof. unfold RadixRAMTrie.word,word;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma lift_word {A:Set} bs:rename Old(@RadixRAMTrie.word A bs)=word bs.
Proof. unfold RadixRAMTrie.word,word;induction bs;cbn [stream datum rename map];rewrite ?IHbs;reflexivity. Qed.
Lemma sub_value {A D:Set} v(f:A->term label D):sub_term f(rename Old(@RadixRAMTrie.value A v))=value v.
Proof. destruct v as[[[s a]e]|];[unfold value;cbn[RadixRAMTrie.value RadixRAMTrie.payload rename sub_term map];rewrite !sub_word,?lift_word|reflexivity];reflexivity. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@RadixRAMTrie.store A t))=store t.
Proof. unfold store;induction t;[reflexivity|change(sub_term f(rename Old(node(RadixRAMTrie.New RadixRAMTrie.Tip)[RadixRAMTrie.value(Some v)]))=rename Old(node(RadixRAMTrie.New RadixRAMTrie.Tip)[RadixRAMTrie.value(Some v)]));cbn[rename sub_term map];rewrite sub_value;reflexivity|cbn[RadixRAMTrie.store rename sub_term map];now rewrite IHt1,IHt2]. Qed.
Lemma copy_word {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(rowop Rows.Copy)[o]))(1+2*length bs)(1+2*length bs)
 (equation(node(rowop Rows.Copied)[word bs;word bs])o).
Proof. pose proof(@RadixRAMTrie.copy_word unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Definition esc s:=ind(I.escope s).
Lemma scope_rules x y:table(esc x)(esc y)=option_map(place esc)(S.table x y).
Proof. unfold esc,ind;rewrite inherited,RadixRAMTrie.inherited,I.scope_rules;destruct(S.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma scope_word {A D:Set} bs(f:A->term label D):sub_term f(rename esc(@S.bitword A bs))=word bs.
Proof. unfold S.bitword,word;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma inc {A:Set} bs(o:term label A):exists d,W.path pos table(equation(word bs)(node(bits Bits.Inc)[o]))d d(equation(node(bits(Bits.Return true))[word(increment bs)])o)/\d<=2*length bs+1.
Proof. destruct(@S.increment_word unit bs(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ esc(fun _:unit=>o)S.pos pos S.table table(fun _=>eq_refl)scope_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !scope_word in Run. Qed.
Lemma write {A:Set} k t v(o:term label A):RadixRAMTrie.fits(length k)t->W.path pos table(writing(store t)(word k)(value(Some v))o)(3*length k+2)(3*length k+2)
 (equation(node(tr RadixRAMTrie.Reply)[store(RadixRAMTrie.write k v t);value(RadixRAMTrie.read k t)])o).
Proof. intro Fit;pose proof(@RadixRAMTrie.write_path unit k t Fit v(var tt))as P;
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table(fun _=>eq_refl)inherited _ _ _ _ P)as W0.
 change (@RadixRAMTrie.payload unit v) with (@RadixRAMTrie.value unit (Some v)) in W0.
 cbn[RadixRAMTrie.set_at RadixRAMTrie.reply graft place rename sub_graph sub_term map]in W0;now rewrite !sub_store,!sub_value,sub_word in W0. Qed.
Definition registered w xs t:=RadixRAMTrie.fits w t /\forall k,length k=w->RadixRAMTrie.read k t=nth_error xs(number k).
Lemma empty_index w:registered w [] RadixRAMTrie.Empty.
Proof. split;[constructor|];intros k K;rewrite RadixRAMTrie.empty_read;destruct(number k);reflexivity. Qed.
Lemma register w xs t key v:registered w xs t->length key=w->number key=length xs->registered w(xs++[v])(RadixRAMTrie.write key v t).
Proof. intros[Fit Read] W K;split;[rewrite <-W;apply RadixRAMTrie.update_shape;now rewrite W|].
 intros j J;rewrite RadixRAMTrie.read_write by (rewrite W;auto);destruct(list_eq_dec Bool.bool_dec key j)as[<-|Ne].
 - rewrite nth_error_app2,K,Nat.sub_diag by lia;reflexivity.
 - rewrite Read by assumption;destruct(Nat.lt_ge_cases(number j)(length xs))as[L|G];[now rewrite nth_error_app1 by assumption|].
   assert(Strict:length xs<number j)by(destruct(Nat.eq_dec(length xs)(number j));[exfalso;apply Ne,RadixRAMTrie.digits_unique;congruence|lia]).
   rewrite(proj2(nth_error_None xs(number j))) by lia;rewrite nth_error_app2 by lia;destruct(number j-length xs)eqn:Diff;[lia|];destruct n;reflexivity.
Qed.
Lemma inc_length k:length k<=length(increment k).
Proof. induction k as[|[|]k IH];cbn;lia. Qed.
Lemma initial_zero w:number(repeat false w)=0.
Proof. induction w;cbn[number repeat Nat.b2n];lia. Qed.
Lemma lift_index_word {A:Set} bs:rename ind(@I.word A bs)=word bs.
Proof. unfold I.word,word;induction bs;cbn [stream datum rename map];rewrite ?IHbs;reflexivity. Qed.
Lemma row_view {A:Set} s a e rs:@rows A(((s,a),e)::rs)=node(ind(I.New(I.Row s)))[word a;word e;rows rs].
Proof. unfold rows;cbn[I.rows rename map];now rewrite !lift_index_word. Qed.
Lemma val_view {A:Set} s a e:@value A(Some((s,a),e))=node(tr(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold value;cbn[RadixRAMTrie.value RadixRAMTrie.payload rename map];now rewrite !lift_word. Qed.
Lemma insert_row {A:Set} k t v rs(o:term label A):RadixRAMTrie.fits(length k)t->RadixRAMTrie.read k t=None->exists d,
 W.path pos table(loop(rows(v::rs))(word k)(store t)o)d d(loop(rows rs)(word(increment k))(store(RadixRAMTrie.write k v t))o)/\d<=7*length k+10.
Proof. intros Fit Absent;destruct v as[[s a]e];set(t':=RadixRAMTrie.write k(s,a,e)t).
 set(next:=node(New Advance)[store t';rows rs;o]).
 destruct(@inc A k next)as[d[P C]]. exists(1+((1+2*length k)+(1+((3*length k+2)+(1+(1+(d+1)))))));split;[|lia].
 rewrite row_view;eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy_word|].
 pose proof(@write A k t(s,a,e)(node(New Keep)[word k;rows rs;o]) Fit)as Save;rewrite Absent,val_view in Save.
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Save|].
 do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[exact P|apply W.one,W.firing;reflexivity].
Qed.
Theorem build {A:Set} w rs:forall xs k t(o:term label A),registered w xs t->length k=w->number k=length xs->length xs+length rs<2^w->
 exists t' k' d,W.path pos table(loop(rows rs)(word k)(store t)o)d d(built(store t')(word k')o)/\registered w(xs++rs)t' /\
 length k'=w /\number k'=length xs+length rs /\d<=length rs*(7*w+10)+1.
Proof. induction rs as[|v rs IH];intros xs k t o Reg Len Num Bound.
 - exists t,k,1;split;[apply W.one,W.firing;reflexivity|];rewrite app_nil_r,Nat.add_0_r;repeat split;try exact(proj1 Reg);try exact(proj2 Reg);auto.
 - destruct(@insert_row A k t v rs o ltac:(rewrite Len;apply Reg) ltac:(rewrite(proj2 Reg _ Len),Num;apply nth_error_None;lia))as[a[Ins C]].
   assert(L:length(increment k)=w)by(pose proof(inc_length k);assert(U:length(increment k)<=w)by(apply S.F.increment_fits;cbn[length]in Bound;lia);lia).
   assert(N:number(increment k)=length(xs++[v]))by(rewrite increment_value,length_app;cbn[length];lia).
   destruct(IH(xs++[v])(increment k)(RadixRAMTrie.write k v t)o (@register w xs t k v Reg Len Num) L N ltac:(rewrite length_app;cbn[length]in *;lia))as[z[k'[b[Out[Directory[L'[N' Cost]]]]]]].
   exists z,k',(a+b);split;[eapply W.link;eassumption|split;[rewrite <-app_assoc in Directory;exact Directory|split;[exact L'|split]]].
   + rewrite length_app in N';cbn[length]in *;lia.
   + cbn[length Nat.mul];lia.
Qed.
From PTSrk.ExplicitPTS Require Import RAMLayout RecordCodec.
Lemma index_rules x y:table(ind x)(ind y)=option_map(place ind)(I.table x y).
Proof. unfold ind;rewrite inherited,RadixRAMTrie.inherited;destruct(I.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Definition marks {A:Set} n:=rename ind(@I.marks A n).
Lemma marks_sub {A D:Set} n(f:A->term label D):sub_term f(rename ind(@I.marks A n))=marks n.
Proof. unfold marks;induction n;cbn [I.marks rename sub_term map];rewrite ?IHn;reflexivity. Qed.
Lemma index_word_sub {A D:Set} x(f:A->term label D):sub_term f(rename ind(@I.word A x))=word x.
Proof. unfold I.word,word;induction x;cbn [stream datum rename sub_term map];rewrite ?IHx;reflexivity. Qed.
Lemma rows_sub {A D:Set} rs(f:A->term label D):sub_term f(rename ind(@I.rows A rs))=rows rs.
Proof. induction rs as[|[[s a]e]rs IH];[reflexivity|cbn[I.rows rename sub_term map];rewrite IH,row_view,!index_word_sub;reflexivity]. Qed.
Definition bank {A:Set} mode t(o:term label A):=graft ind(fun _:unit=>node(New Open)[o])(@I.bank unit mode t(var tt)).
Definition completed {A:Set} mode t k n(o:term label A):=equation(node(New(Directory mode))[store t;word k;marks n])o.
Definition outcome {A:Set} w mode ws(o:term label A)g:=if S.accepted mode ws then exists x rs n t k,
 I.B.extracted mode(records(map number ws))x n /\map I.decoded rs=emit 0 x[] /\Forall(I.uniform w)rs /\registered w rs t /\
 length k=w /\number k=length rs /\g=completed mode t k n o else g=equation(node(hd E)[])o.
Theorem connected_directory {A:Set} mode w ws t(o:term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank mode t o)d d g /\outcome w mode ws o g/\d<=775*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E;destruct(@I.connected_index_width unit mode w ws t(var tt) Q Width Rg E)as[g[d[P[Good Charge]]]].
 pose proof(@W.transferred _ _ _ _ ind(fun _:unit=>node(New Open)[o])I.pos pos I.table table(fun _=>eq_refl)index_rules _ _ _ _ P)as Seed.
 fold(bank mode t o)in Seed;fold q in Charge;unfold I.width_outcome in Good;unfold outcome;destruct(S.accepted mode ws)eqn:OK.
 - destruct Good as[x[rs[n[Read[Emit[All ->]]]]]];cbn[I.completed graft place rename sub_graph sub_term map]in Seed;rewrite rows_sub,marks_sub in Seed.
   assert(Sz:length rs=CompactRecords.nodes x)by(pose proof(f_equal (@length Framing.record)Emit)as L;rewrite length_map,emitted_size in L;cbn in L;lia).
   pose proof(@I.count_rows mode _ x n Read)as Cnt;pose proof(I.B.word_bound ws)as Bnd;fold q in Bnd.
   destruct rs as[|[[s a]e]rs];[destruct x;discriminate Emit|].
   assert(Le:length e=w)by(inversion All;subst;apply H1).
   set(key:=repeat false(length e));set(src:=((s,a),e)::rs : list I.entry).
   assert(K:length key=w)by(unfold key;now rewrite repeat_length).
   assert(Fits:length src<2^w). { eapply Nat.le_lt_trans;[|exact Q];eapply Nat.le_trans;[|exact Bnd];apply Nat.eq_le_incl;etransitivity;[exact Sz|exact Cnt]. }
   destruct(@build A w src [] key RadixRAMTrie.Empty(node(New(Finish mode))[marks n;o])(empty_index w) K (initial_zero _)
     ltac:(exact Fits))as[z[k[d'[Run[Reg[L[N Cost]]]]]]].
   exists(completed mode z k n o),(d+(1+(1+((1+2*length e)+(1+(d'+1))))));split.
   + eapply W.link;[exact Seed|];rewrite row_view.
     do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply zeros|].
     unfold src in Run;rewrite row_view in Run.
     eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
   + split;[exists x,src,n,z,k;split;[exact Read|split;[exact Emit|split;[exact All|split;[exact Reg|split;[exact L|split;[exact N|reflexivity]]]]]]|].
     assert(SzB:length src<=q)by(eapply Nat.le_trans;[|exact Bnd];apply Nat.eq_le_incl;etransitivity;[exact Sz|exact Cnt]);clear -Cost Charge SzB Le;nia.
 - subst g;cbn[graft place rename sub_graph sub_term map]in Seed;exists(equation(node(hd NetWords.E)[])o),(d+1);split;
   [eapply W.link;[exact Seed|apply W.one,W.firing;reflexivity]|split;[reflexivity|nia]].
Qed.
Theorem lookup {A:Set} w k t rs(o:term label A):registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(store t)(node(tr RadixRAMTrie.Read)[word k;o]))d d
 (equation(node(tr RadixRAMTrie.Reply)[store t;value(nth_error rs(number k))])o)/\d<=7*w+8.
Proof.
 intros[Fit Exact] All K;destruct(@RadixRAMTrie.read_path unit k t ltac:(now rewrite K)(var tt))as[d[P C]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMTrie.get RadixRAMTrie.reply graft place rename sub_graph sub_term map]in Run;rewrite !sub_store,sub_value,sub_word in Run.
 rewrite Exact in Run,C by assumption;exists d;split;[exact Run|];destruct(nth_error rs(number k))as[[[s a]e]|]eqn:N;cbn[RadixRAMTrie.entry_fee]in C;[|lia].
 apply nth_error_In in N;apply Forall_forall with(x:=(s,a,e))in All;[destruct All as[L M];cbn in L,M;lia|exact N].
Qed.
Definition controls:=[Open;Init false;Init true;Zero;Back false;Back true;Zeroed;Loop;Keep;Ensure;Advance;Finish false;Finish true;Built;Directory false;Directory true]++
 flat_map(fun s=>[First false s;First true s;Put s])R.smalls.
Definition labels:=map Old RadixRAMTrie.labels++map New controls.
Theorem finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMTrie.finite_signature|right;apply in_map];unfold controls;apply in_or_app;destruct c;
 try solve[left;try destruct mode;try destruct d;cbn;tauto]. all:right;apply in_flat_map;exists id;split;[apply R.all_small|try destruct mode;cbn;tauto]. Qed.
Print Assumptions connected_directory.
Print Assumptions lookup.
Print Assumptions finite_signature.
Print Assumptions signature.
