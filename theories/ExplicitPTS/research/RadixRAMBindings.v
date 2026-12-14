From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout.
From PTSrk.ExplicitPTS.research Require RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive control:Set:=Saved|Dispose|Second|Finished|Installed|Begin|Advance|Height|Active|Test|Seek|Got|Obtain|Shift|Out|Hit|Miss|Denied.
Inductive label:Set:=Old(s:RadixRAMCast.label)|New(c:control).
Definition cur s:=Old(RadixRAMCast.cur s).
Definition tr s:=cur(RadixRAMCursor.paths(RadixRAMPaths.Old(RadixRAMLiteral.core(RadixRAMChild.Old(RadixRAMBuild.Old s))))).
Definition ar s:=cur(RadixRAMCursor.Old s).
Definition idx s:=Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old s))))))).
Definition gate s:=tr(RadixRAMTrie.New s).
Definition row c:=cur(RadixRAMCursor.row c).
Definition drop c:=cur(RadixRAMCursor.child_l c).
Definition num c:=cur(RadixRAMCursor.num c).
Definition alu c:=ar(RadixRAMArithmetic.New c).
Definition pos k:=match k with Old s=>RadixRAMCast.pos s|New Installed|New Active|New Hit|New Miss=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMCast.aux s|New Saved|New Installed=>1
 |New Begin|New Got|New Denied=>3|New Seek|New Out|New Obtain|New Hit=>4|New Shift=>5|_=>2 end.
Definition word {A:Set} k:=rename tr(@RadixRAMTrie.word A k).
Definition store {A:Set} t:=rename tr(@RadixRAMTrie.store A t).
Definition val {A:Set} x:=rename tr(@RadixRAMTrie.value A x).
Definition fetch {A:Set} m k(o:term label A):=equation m(node(gate RadixRAMTrie.Read)[k;o]).
Definition put {A:Set} s m k a e(o:term label A):=equation m(node(gate RadixRAMTrie.Put)[k;node(gate(RadixRAMTrie.Value s))[a;e];node(New Saved)[o]]).
Definition installed {A:Set} m(o:term label A):=equation(node(New Installed)[m])o.
Definition push {A:Set} m h p(o:term label A):=equation h(node(row Rows.Copy)[node(New Begin)[p;m;o]]).
Definition active {A:Set} m h(o:term label A):=equation(node(New Active)[m;h])o.
Definition pop {A:Set} m h(o:term label A):=equation h(node(num Bits.Dec)[node(New Height)[m;o]]).
Definition resolve {A:Set} m h k(o:term label A):=equation h(node(alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[k;node(New Test)[m;o]]).
Definition hit {A:Set} m h sh p(o:term label A):=equation(node(New Hit)[m;h;sh;p])o.
Definition miss {A:Set} m h(o:term label A):=equation(node(New Miss)[m;h])o.
Definition select {A:Set} ord m z h k(o:term label A):=match ord with Gt=>equation z(node(num Bits.Dec)[node(New Seek)[m;h;k;o]])
 |_=>equation z(node(drop RadixRAMChild.Discard)[node(New Second)[k;node(New Denied)[m;h;o]]])end.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Saved,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply))))))))))))))))=>Some(equation(v 1)(node(New Dispose)[(v 0);(v 2)]))
 |Dispose,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.None_))))))))))))))))=>Some(installed(v 0)(v 1))
 |Dispose,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value _)))))))))))))))))=>Some(equation(v 0)(node(drop RadixRAMChild.Discard)[node(New Second)[(v 1);node(New Finished)[(v 2);(v 3)]]]))
 |Second,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))=>Some(equation(v 0)(node(drop RadixRAMChild.Discard)[(v 1)]))
 |Finished,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))=>Some(installed(v 0)(v 1))
 |Begin,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))))))=>Some(put R.zero (v 3)(v 0)(v 2)(word[])(node(New Advance)[(v 1);(v 4)]))
 |Advance,New Installed=>Some(equation(v 1)(node(num Bits.Inc)[node(New Height)[(v 0);(v 2)]]))
 |Height,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))))))))))))))))=>Some(active(v 1)(v 0)(v 2))
 |Test,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned _ ord)))))))))))=>Some(select ord (v 3)(v 0)(v 1)(v 2)(v 4))
 |Denied,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))=>Some(miss(v 0)(v 1)(v 2))
 |Seek,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))))))))))))))))=>Some(fetch (v 1)(v 0)(node(New Got)[(v 2);(v 3);(v 4)]))
 |Got,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply))))))))))))))))=>Some(equation(v 1)(node(New Obtain)[(v 0);(v 2);(v 3);(v 4)]))
 |Obtain,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value _)))))))))))))))))=>Some(equation(v 1)(node(drop RadixRAMChild.Discard)[node(New Shift)[(v 0);(v 2);(v 3);(v 4);(v 5)]]))
 |Shift,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))=>Some(equation(v 3)(node(num Bits.Inc)[node(New Out)[(v 1);(v 2);(v 0);(v 4)]]))
 |Out,Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))))))))))))))))=>Some(hit(v 1)(v 2)(v 0)(v 3)(v 4))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMCast.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMCast.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:Datatypes.comparison|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMCast.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMCast.pos pos RadixRAMCast.aux aux RadixRAMCast.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMCast.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.





Lemma cur_rules x y:table(cur x)(cur y)=option_map(place cur)(RadixRAMCursor.table x y).
Proof. unfold cur;rewrite inherited,RadixRAMCast.cur_rules;destruct(RadixRAMCursor.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma ar_rules x y:table(ar x)(ar y)=option_map(place ar)(RadixRAMArithmetic.table x y).
Proof. unfold ar;rewrite cur_rules,RadixRAMCursor.inherited;destruct(RadixRAMArithmetic.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma tr_rules x y:table(tr x)(tr y)=option_map(place tr)(RadixRAMTrie.table x y).
Proof. unfold tr;rewrite cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited,RadixRAMLiteral.child_rules,RadixRAMChild.inherited,RadixRAMBuild.inherited;destruct(RadixRAMTrie.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma idx_rules x y:table(idx x)(idx y)=option_map(place idx)(RadixRAMIndex.table x y).
Proof. unfold idx;rewrite inherited,RadixRAMCast.inherited,RadixRAMMark.inherited,RadixRAMBranch.inherited,RadixRAMContract.inherited,RadixRAMSubstitute.inherited,RadixRAMPrefix.inherited,RadixRAMToken.inherited;destruct(RadixRAMIndex.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMArithmetic.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma tr_word {A D:Set} k(f:A->term label D):sub_term f(rename tr(@RadixRAMTrie.word A k))=word k. Proof. word_proof k. Qed.
Lemma cur_word {A D:Set} k(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.word A k))=word k. Proof. word_proof k. Qed.
Lemma ar_word {A D:Set} k(f:A->term label D):sub_term f(rename ar(@RadixRAMArithmetic.word A k))=word k. Proof. word_proof k. Qed.
Lemma idx_word {A D:Set} k(f:A->term label D):sub_term f(rename idx(@RadixRAMIndex.word A k))=word k. Proof. word_proof k. Qed.
Lemma tr_value {A D:Set} r(f:A->term label D):sub_term f(rename tr(@RadixRAMTrie.value A r))=val r.
Proof. destruct r as[[[s a]e]|];[cbn[RadixRAMTrie.value RadixRAMTrie.payload rename sub_term map];now rewrite !tr_word|reflexivity]. Qed.
Lemma tr_store {A D:Set} t(f:A->term label D):sub_term f(rename tr(@RadixRAMTrie.store A t))=store t.
Proof. induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename tr(node(RadixRAMTrie.New RadixRAMTrie.Tip)[RadixRAMTrie.value(Some(s,a,e))]))=
    rename tr(node(RadixRAMTrie.New RadixRAMTrie.Tip)[RadixRAMTrie.value(Some(s,a,e))]));cbn[rename sub_term map];now rewrite tr_value.
 - cbn[RadixRAMTrie.store rename sub_term map];now rewrite L,R'. Qed.
Lemma read {A:Set} k t(o:term label A):RadixRAMTrie.fits(length k)t->exists n,W.path pos table(fetch(store t)(word k)o)n n
 (equation(node(gate RadixRAMTrie.Reply)[store t;val(RadixRAMTrie.read k t)])o) /\ n<=3*length k+2*RadixRAMTrie.entry_fee(RadixRAMTrie.read k t)+8.
Proof. intro Fit;destruct(@RadixRAMTrie.read_path unit k t Fit(var tt))as[n[P C]];exists n;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ tr(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table(fun _=>eq_refl)tr_rules _ _ _ _ P)as G.
 cbn[RadixRAMTrie.get RadixRAMTrie.reply graft place rename sub_graph sub_term map]in G;now rewrite !tr_store,tr_word,tr_value in G. Qed.
Lemma install_begin {A:Set} k t s a e(o:term label A):RadixRAMTrie.fits(length k)t->W.path pos table(put s(store t)(word k)(word a)(word e)o)(3*length k+2)(3*length k+2)
 (equation(node(gate RadixRAMTrie.Reply)[store(RadixRAMTrie.write k(s,a,e)t);val(RadixRAMTrie.read k t)])(node(New Saved)[o])).
Proof. intro Fit;pose proof(@RadixRAMTrie.write_path unit k t Fit (s,a,e)(var tt))as P.
 pose proof(@W.transferred _ _ _ _ tr(fun _:unit=>node(New Saved)[o])RadixRAMTrie.pos pos RadixRAMTrie.table table(fun _=>eq_refl)tr_rules _ _ _ _ P)as G.
 cbn[RadixRAMTrie.set_at RadixRAMTrie.payload RadixRAMTrie.reply graft place rename sub_graph sub_term map]in G;now rewrite !tr_store,!tr_word,tr_value in G. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(drop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMCursor.erase unit k(var tt))as P;pose proof(@W.transferred _ _ _ _ cur(fun _:unit=>o)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)cur_rules _ _ _ _ P)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !cur_word in G. Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMCursor.copy unit k(var tt))as P;pose proof(@W.transferred _ _ _ _ cur(fun _:unit=>o)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)cur_rules _ _ _ _ P)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !cur_word in G. Qed.
Lemma inc {A:Set} k(o:term label A):exists d,W.path pos table(equation(word k)(node(num Bits.Inc)[o]))d d(equation(node(num(Bits.Return true))[word(increment k)])o)/\d<=2*length k+1.
Proof. destruct(@RadixRAMCursor.inc unit k(var tt))as[d[P C]];exists d;split;[|assumption];pose proof(@W.transferred _ _ _ _ cur(fun _:unit=>o)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)cur_rules _ _ _ _ P)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !cur_word in G. Qed.
Lemma dec {A:Set} k(o:term label A):exists d,W.path pos table(equation(word k)(node(num Bits.Dec)[o]))d d(equation(node(num(Bits.Return true))[word(Bits.decrement k)])o)/\d<=2*length k+1.
Proof. destruct(@RadixRAMIndex.dec unit k(var tt))as[d[P C]];exists d;split;[|assumption];pose proof(@W.transferred _ _ _ _ idx(fun _:unit=>o)RadixRAMIndex.pos pos RadixRAMIndex.table table(fun _=>eq_refl)idx_rules _ _ _ _ P)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !idx_word in G. Qed.
Lemma reclaim {A:Set} x t(o:term label A):exists n,W.path pos table(equation(node(gate RadixRAMTrie.Reply)[store t;val x])(node(New Saved)[o]))n n(installed(store t)o)/\n<=RadixRAMTrie.entry_fee x+6.
Proof. destruct x as[[[s a]e]|].
 - exists(1+(1+((1+length a)+(1+((1+length e)+1)))));split;[|cbn[RadixRAMTrie.entry_fee];lia].
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
 - exists 2;split;[eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]|cbn;lia]. Qed.
Theorem install {A:Set} k t s a e(o:term label A):RadixRAMTrie.fits(length k)t->exists n,W.path pos table(put s(store t)(word k)(word a)(word e)o)n n
 (installed(store(RadixRAMTrie.write k(s,a,e)t))o)/\n<=3*length k+RadixRAMTrie.entry_fee(RadixRAMTrie.read k t)+8.
Proof. intro Fit;destruct(@reclaim A(RadixRAMTrie.read k t)(RadixRAMTrie.write k(s,a,e)t)o)as[n[P C]];exists((3*length k+2)+n);split;[eapply W.link;[apply install_begin,Fit|exact P]|lia]. Qed.
Definition domain(p:list bool):I.entry:=(R.zero,p,[]).
Definition shaped w (v:option I.entry):=match v with None=>True|Some(s,a,e)=>s=R.zero/\length a=w/\e=[]end.
Record represents w (ds:list(list bool))t:Prop:=Scope {
 fits:RadixRAMTrie.fits w t;
 shape_of:forall k,length k=w->shaped w(RadixRAMTrie.read k t);
 bound_at:forall k,length k=w->number k<length ds->RadixRAMTrie.read k t=option_map domain(nth_error ds(number k)) }.
Lemma empty_scope w:represents w [] RadixRAMTrie.Empty.
Proof. constructor;[constructor|intros;rewrite RadixRAMTrie.empty_read;exact I|intros;cbn in *;lia]. Qed.
Lemma shaped_fee w v:shaped w v->RadixRAMTrie.entry_fee v<=w.
Proof. destruct v as[[[s a]e]|];[intros[_[L ->]];cbn[RadixRAMTrie.entry_fee length];lia|cbn;lia]. Qed.
Lemma extend w ds t h p:represents w ds t->length h=w->number h=length ds->length p=w->represents w(ds++[p])(RadixRAMTrie.write h(domain p)t).
Proof. intros[F Rows At]H N P;constructor.
 - rewrite <-H;apply RadixRAMTrie.update_shape;now rewrite H.
 - intros k K;rewrite RadixRAMTrie.read_write by (rewrite H;auto);destruct(list_eq_dec Bool.bool_dec h k);[cbn[domain shaped];auto|auto].
 - intros k K Lt;rewrite length_app in Lt;cbn[length]in Lt;rewrite RadixRAMTrie.read_write by(rewrite H;auto);destruct(list_eq_dec Bool.bool_dec h k)as[<-|Ne].
   + rewrite nth_error_app2,N,Nat.sub_diag by lia;reflexivity.
   + assert(I0:number k<length ds)by(destruct(Nat.eq_dec(number k)(length ds));[exfalso;apply Ne,RadixRAMTrie.digits_unique;congruence|lia]).
     rewrite nth_error_app1 by assumption;auto. Qed.
Lemma leave w ds p t:represents w(ds++[p])t->represents w ds t.
Proof. intros[F Safe At];constructor;auto;intros k K Lt;rewrite At,nth_error_app1 by(rewrite ?length_app;cbn[length];lia);reflexivity. Qed.
Theorem push_local {A:Set} w ds t h p(o:term label A):represents w ds t->length h=w->number h=length ds->length p=w->S(length ds)<2^w->
 let t':=RadixRAMTrie.write h(domain p)t in exists n,W.path pos table(push(store t)(word h)(word p)o)n n(active(store t')(word(increment h))o)/\
 represents w(ds++[p])t'/\length(increment h)=w/\number(increment h)=length(ds++[p])/\n<=8*w+15.
Proof. intros State H N P Space t';destruct(@install A h t R.zero p[](node(New Advance)[word h;o])ltac:(rewrite H;exact(fits State)))as[a[I0 C]].
 destruct(@inc A h(node(New Height)[store t';o]))as[b[B0 Bc]].
 exists((1+2*length h)+(1+(a+(1+(b+1)))));split.
 - eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact I0|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact B0|apply W.one,W.firing;reflexivity].
 - pose proof(@shaped_fee w _ (shape_of State h H))as Fee;split;[apply extend;assumption|split;[apply RadixRAMPaths.inc_width;lia|split;[rewrite increment_value,length_app;cbn[length];lia|lia]]]. Qed.
Theorem pop_local {A:Set} w ds p t h(o:term label A):represents w(ds++[p])t->length h=w->number h=length(ds++[p])->
 exists n,W.path pos table(pop(store t)(word h)o)n n(active(store t)(word(Bits.decrement h))o)/\
 represents w ds t/\length(Bits.decrement h)=w/\number(Bits.decrement h)=length ds/\n<=2*w+2.
Proof. intros State H N;rewrite length_app in N;cbn[length]in N;destruct(@dec A h(node(New Height)[store t;o]))as[d[P C]].
 exists(d+1);split;[eapply W.link;[exact P|apply W.one,W.firing;reflexivity]|split;[eapply leave;exact State|rewrite Bits.dec_length,Bits.dec_value by lia;lia]]. Qed.
Definition lookup(ds:list(list bool))k:=if number k<?length ds then nth_error ds(length ds-S(number k))else None.
Definition answer {A:Set} ds k m h(o:term label A):=match lookup ds k with None=>miss m h o|Some p=>hit m h(word(increment k))(word p)o end.
Lemma selected {A:Set} carry ord(m z h k o:term label A):W.path pos table(equation(node(alu(RadixRAMArithmetic.Returned carry ord))[z;h;k])(node(New Test)[m;o]))1 1(select ord m z h k o).
Proof. apply W.one,W.firing;destruct ord;reflexivity. Qed.
Lemma deny {A:Set} z k h m(o:term label A):exists n,W.path pos table(equation(word z)(node(drop RadixRAMChild.Discard)[node(New Second)[word k;node(New Denied)[m;h;o]]]))n n(miss m h o)/\n<=length z+length k+4.
Proof. exists((1+length z)+(1+((1+length k)+1)));split;[eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]|lia]. Qed.
Theorem resolve_local {A:Set} w ds t h k(o:term label A):represents w ds t->length h=w->number h=length ds->length k=w->
 exists n,W.path pos table(resolve(store t)(word h)(word k)o)n n(answer ds k(store t)(word h)o)/\n<=15*w+25.
Proof.
 intros M H Depth K;set(z:=RadixRAMArithmetic.arithmetic RadixRAMArithmetic.Minus h k false Eq);set(d:=RadixRAMArithmetic.digits z).
 pose proof(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Minus h k false Eq ltac:(lia))as[Width[Order Number]];fold z d in Width,Order,Number.
 assert(O:RadixRAMArithmetic.ordering z=(number h?=number k))by(rewrite Order;unfold RadixRAMArithmetic.terminal_order;destruct(number h?=number k);reflexivity).
 pose proof(@RadixRAMArithmetic.execute unit RadixRAMArithmetic.Minus h k false Eq(var tt)ltac:(lia))as P0.
 pose proof(@W.transferred _ _ _ _ ar(fun _:unit=>node(New Test)[store t;o])RadixRAMArithmetic.pos pos RadixRAMArithmetic.table table(fun _=>eq_refl)ar_rules _ _ _ _ P0)as Run.
 cbn[RadixRAMArithmetic.start RadixRAMArithmetic.ret graft place rename sub_graph sub_term map]in Run;rewrite !ar_word in Run;fold z d in Run;rewrite O in Run.
 unfold answer,lookup;destruct(Nat.ltb_spec(number k)(length ds))as[Yes|No].
 2:{ destruct(@deny A d k(word h)(store t)o)as[f[F C]];exists((3*length h+2)+(1+f));split;[|lia];eapply W.link;[exact Run|];eapply W.link;[apply selected|];
     destruct(Nat.compare_spec(number h)(number k))as[E|E|E];try lia;exact F. }
 assert(Kind:(number h?=number k)=Gt)by(apply Nat.compare_gt_iff;lia);rewrite Kind in Run.
 cbn[RadixRAMArithmetic.numerical Nat.b2n]in Number;fold d in Number.
 assert(Dv:number d=number h-number k).
 { destruct(RadixRAMArithmetic.flags z)eqn:Flag;cbn[Nat.b2n]in Number;[pose proof(NetALU.word_range d)as Fits;rewrite Width in Fits;lia|lia]. }
 set(a:=Bits.decrement d);assert(Wa:length a=w)by(unfold a;rewrite Bits.dec_length;lia);assert(Av:number a=length ds-S(number k))by(unfold a;rewrite Bits.dec_value by lia;lia).
 assert(I0:number a<length ds)by lia;pose proof(bound_at M a Wa I0)as Found;rewrite Av in Found;destruct(nth_error ds(length ds-S(number k)))as[p|]eqn:Slot.
 2:{ apply nth_error_None in Slot;lia. }
 cbn[option_map]in Found;destruct(@dec A d(node(New Seek)[store t;word h;word k;o]))as[i[I1 C1]];fold a in I1.
 destruct(@read A a t(node(New Got)[word h;word k;o])ltac:(rewrite Wa;apply(fits M)))as[j[J C2]];rewrite Found in J,C2;unfold domain in J,C2.
 destruct(@inc A k(node(New Out)[store t;word h;word p;o]))as[f[F C3]].
 exists((3*length h+2)+(1+(i+(1+(j+(1+(1+((1+0)+(1+(f+1))))))))));split.
 - eapply W.link;[exact Run|];eapply W.link;[apply selected|];eapply W.link;[exact I1|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact J|];
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply(@erase A [])|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact F|apply W.one,W.firing;reflexivity].
 - pose proof(shape_of M a Wa)as Entry;rewrite Found in Entry;destruct Entry as[_[Len _]];cbn[RadixRAMTrie.entry_fee length]in C2;lia. Qed.
Definition controls:=[Saved;Dispose;Second;Finished;Installed;Begin;Advance;Height;Active;Test;Seek;Got;Obtain;Shift;Out;Hit;Miss;Denied].
Definition labels:=map Old RadixRAMCast.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMCast.finite_signature|right;apply in_map];destruct c;cbn;tauto. Qed.
Print Assumptions install.
Print Assumptions push_local.
Print Assumptions pop_local.
Print Assumptions resolve_local.
Print Assumptions signature.
Print Assumptions finite_signature.
