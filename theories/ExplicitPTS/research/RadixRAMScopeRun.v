From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine.
From PTSrk.ExplicitPTS.research Require RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Ev:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings.
Inductive fact(T:Type):=Plain(k:P.kind)(p a:T)|Bound(p shift domain:T)|Foreign(p id depth:T)|Missing(p:T).
Arguments Plain {_}. Arguments Bound {_}. Arguments Foreign {_}. Arguments Missing {_}.
Definition numeric(f:fact(list bool)):=match f with Plain k p a=>Plain k(number p)(Ev.argument k(number a))|Bound p s d=>Bound(number p)(number s)(number d)
 |Foreign p a h=>Foreign(number p)(number a)(number h)|Missing p=>Missing(number p)end.
Definition width w(f:fact(list bool)):=match f with Plain _ p a=>length p=w/\length a=w|Bound p s d|Foreign p s d=>length p=w/\length s=w/\length d=w|Missing p=>length p=w end.
Definition at_level(ds:list nat)k:=if k<?length ds then nth_error ds(length ds-S k)else None.
Definition row_value ds k p a:=match k with P.LocalVar=>match at_level ds a with None=>Missing p|Some d=>Bound p(S a)d end
 |P.GlobalVar=>Foreign p a(length ds)|_=>Plain k p a end.
Fixpoint annotate(ds:list nat)(es:list(Ev.activity nat)):=match es with []=>(ds,[])|Ev.Push p::rest=>annotate(ds++[p])rest|Ev.Pop::rest=>annotate(removelast ds)rest
 |Ev.Act k p a::rest=>let '(final,fs):=annotate ds rest in(final,row_value ds k p a::fs)end.
Fixpoint guarded w h(es:list(Ev.activity nat)):=match es with []=>True|Ev.Act _ _ _::xs=>guarded w h xs
 |Ev.Push _::xs=>S h<2^w/\guarded w(S h)xs|Ev.Pop::xs=>0<h/\guarded w(pred h)xs end.
Lemma guards w t:forall h tail,h+Ev.size_ t<2^w->guarded w h tail->guarded w h(Ev.events t++tail).
Proof. induction t as[s|s l IH|s l IH r JH];intros h tail Lim End;cbn [Ev.events Ev.size_]in Lim|-*;try exact End.
 - rewrite <-app_assoc;apply IH;[lia|exact End].
 - rewrite <-app_assoc;apply IH;[lia|];destruct(Ev.binds(Ev.pc s));cbn[List.app guarded];rewrite <-app_assoc.
   + split;[lia|apply JH;[lia|cbn[guarded];split;[lia|exact End]]].
   + apply JH;[lia|exact End]. Qed.
Lemma balanced t:forall ds tail, fst(annotate ds(Ev.events t++tail))=fst(annotate ds tail).
Proof. induction t as[s|s l IH|s l IH r JH];intros ds tail;cbn[Ev.events].
 - cbn[List.app annotate];destruct(annotate ds tail);reflexivity.
 - rewrite <-app_assoc,IH;cbn[List.app annotate];destruct(annotate ds tail);reflexivity.
 - rewrite <-app_assoc,IH;destruct(Ev.binds(Ev.pc s));cbn[List.app annotate];rewrite <-app_assoc,JH;cbn[List.app annotate].
   + rewrite removelast_app by discriminate;cbn[removelast];rewrite app_nil_r;destruct(annotate ds tail);reflexivity.
   + destruct(annotate ds tail);reflexivity. Qed.
Inductive control:Set:=Loop|Next|Local|Global|EmitPlain(k:P.kind)|EmitBound|EmitMissing|EmitGlobal|FNil|FPlain(k:P.kind)|FBound|FMissing|FGlobal|Ready|Prepare|Init|Seal|Resolved.
Inductive label:Set:=Old(s:Ev.label)|New(c:control).
Definition bnd s:=Old(Ev.Old(P.Old s)).
Definition bg c:=bnd(Bnd.New c).
Definition ev c:=Old(Ev.New c).
Definition row c:=bnd(Bnd.row c).
Definition num c:=bnd(Bnd.num c).
Definition alu c:=bnd(Bnd.alu c).
Definition pos k:=match k with Old s=>Ev.pos s|New FNil|New(FPlain _)|New FBound|New FMissing|New FGlobal|New Ready|New Resolved=>true|_=>false end.
Definition aux k:=match k with Old s=>Ev.aux s|New FNil=>0|New Prepare|New Init|New Seal|New Next|New EmitMissing|New FMissing=>2
 |New Global=>5|New Resolved|New EmitBound|New EmitGlobal|New FBound|New FGlobal=>4|_=>3 end.
Definition word {A:Set} k:=rename bnd(@Bnd.word A k).
Definition store {A:Set} t:=rename bnd(@Bnd.store A t).
Fixpoint tape {A:Set}(xs:list(Ev.activity(list bool))):term label A:=match xs with []=>node(ev Ev.Empty)[]|Ev.Act k p a::es=>node(ev(Ev.Action k))[word p;word a;tape es]
 |Ev.Push p::es=>node(ev Ev.Enter)[word p;tape es]|Ev.Pop::es=>node(ev Ev.Leave)[tape es]end.
Fixpoint facts {A:Set}(xs:list(fact(list bool))):term label A:=match xs with []=>node(New FNil)[]|Plain k p a::es=>node(New(FPlain k))[word p;word a;facts es]
 |Bound p s d::es=>node(New FBound)[word p;word s;word d;facts es]|Foreign p a h::es=>node(New FGlobal)[word p;word a;word h;facts es]|Missing p::es=>node(New FMissing)[word p;facts es]end.
Definition run {A:Set} xs m h(o:term label A):=equation xs(node(New Loop)[m;h;o]).
Definition ready {A:Set} m h fs(o:term label A):=equation(node(New Ready)[m;h;fs])o.
Definition push {A:Set} m h p(o:term label A):=equation h(node(row Rows.Copy)[node(bg Bnd.Begin)[p;m;o]]).
Definition pop {A:Set} m h(o:term label A):=equation h(node(num Bits.Dec)[node(bg Bnd.Height)[m;o]]).
Definition resolve {A:Set} m h k(o:term label A):=equation h(node(alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[k;node(bg Bnd.Test)[m;o]]).
Definition action {A:Set} k p a rest m h(o:term label A):=match k with P.LocalVar=>resolve m h a(node(New Local)[p;rest;o])
 |P.GlobalVar=>equation h(node(row Rows.Copy)[node(New Global)[p;a;rest;m;o]])
 |_=>run rest m h(node(New(EmitPlain k))[p;a;o])end.
Definition src s:=bnd(Bnd.cur(RadixRAMCursor.paths(RadixRAMPaths.Old(RadixRAMLiteral.core(RadixRAMChild.Old s))))).
Definition visit {A:Set} m p(o:term label A):=equation p(node(Old(Ev.row Rows.Copy))[node(Old(Ev.use P.Save))[m;node(ev Ev.Decode)[node(ev Ev.Empty)[];o]]]).
Definition start {A:Set} m p(o:term label A):=equation p(node(src(RadixRAMBuild.New RadixRAMBuild.Zero))[node(New Prepare)[m;o]]).
Definition resolved {A:Set} m env h fs(o:term label A):=equation(node(New Resolved)[m;env;h;fs])o.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Prepare,Old(Ev.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.New RadixRAMBuild.Zeroed))))))))))))))))))=>Some(visit(v 2)(v 0)(node(New Init)[v 1;v 3]))
 |Init,Old(Ev.New Ev.Emitted)=>Some(run(v 1)(node(bnd(Bnd.gate RadixRAMTrie.Nil))[])(v 2)(node(New Seal)[v 0;v 3]))
 |Seal,New Ready=>Some(resolved(v 3)(v 0)(v 1)(v 2)(v 4))
 |Loop,Old(Ev.New Ev.Empty)=>Some(ready(v 0)(v 1)(node(New FNil)[])(v 2))
 |Loop,Old(Ev.New Ev.Enter)=>Some(push(v 2)(v 3)(v 0)(node(New Next)[(v 1);(v 4)]))
 |Loop,Old(Ev.New Ev.Leave)=>Some(pop(v 1)(v 2)(node(New Next)[(v 0);(v 3)]))
 |Loop,Old(Ev.New(Ev.Action k))=>Some(action k(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))
 |Next,Old(Ev.Old(P.Old(Bnd.New Bnd.Active)))=>Some(run(v 2)(v 0)(v 1)(v 3))
 |Local,Old(Ev.Old(P.Old(Bnd.New Bnd.Hit)))=>Some(run(v 5)(v 0)(v 1)(node(New EmitBound)[(v 4);(v 2);(v 3);(v 6)]))
 |Local,Old(Ev.Old(P.Old(Bnd.New Bnd.Miss)))=>Some(run(v 3)(v 0)(v 1)(node(New EmitMissing)[(v 2);(v 4)]))
 |Global,Old(Ev.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))))=>Some(run(v 4)(v 5)(v 0)(node(New EmitGlobal)[(v 2);(v 3);(v 1);(v 6)]))
 |EmitPlain k,New Ready=>Some(ready(v 0)(v 1)(node(New(FPlain k))[(v 3);(v 4);(v 2)])(v 5))
 |EmitBound,New Ready=>Some(ready(v 0)(v 1)(node(New FBound)[(v 3);(v 4);(v 5);(v 2)])(v 6))
 |EmitGlobal,New Ready=>Some(ready(v 0)(v 1)(node(New FGlobal)[(v 3);(v 4);(v 5);(v 2)])(v 6))
 |EmitMissing,New Ready=>Some(ready(v 0)(v 1)(node(New FMissing)[(v 3);(v 2)])(v 4))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(Ev.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(Ev.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:Ev.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:Ev.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|k:Datatypes.comparison|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(Ev.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old Ev.pos pos Ev.aux aux Ev.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)Ev.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(Bnd.table x y).
Proof. unfold bnd;rewrite inherited,Ev.inherited,P.inherited;destruct(Bnd.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,Ev.word,P.word,Bnd.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma bnd_word {A D:Set} k(f:A->term label D):sub_term f(rename bnd(@Bnd.word A k))=word k. Proof. word_proof k. Qed.
Lemma ev_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@Ev.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_val {A D:Set} r(f:A->term label D):sub_term f(rename bnd(@Bnd.val A r))=rename bnd(@Bnd.val D r).
Proof. destruct r as[[[s a]e]|];[change(sub_term f(rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]))=rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]));cbn[rename sub_term map];now rewrite !bnd_word|reflexivity]. Qed.
Lemma bnd_store {A D:Set} t(f:A->term label D):sub_term f(rename bnd(@Bnd.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Tip)[Bnd.val(Some(s,a,e))]))=
    rename bnd(node(Bnd.gate RadixRAMTrie.Tip)[Bnd.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite bnd_val.
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Pair)[Bnd.store l;Bnd.store r]))=
    rename bnd(node(Bnd.gate RadixRAMTrie.Pair)[Bnd.store l;Bnd.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.
Lemma ev_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@Ev.store A t))=store t.
Proof. rewrite <-(@bnd_store A D t f);unfold Ev.store,P.store;rewrite !rename_twice;reflexivity. Qed.
Local Ltac from_bind o P0:=let G:=fresh in pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[Bnd.push Bnd.pop Bnd.active Bnd.resolve Bnd.hit Bnd.miss graft place rename sub_graph sub_term map]in G;rewrite ?bnd_store,?bnd_word in G;exact G.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@Bnd.copy unit k(var tt))as P0;from_bind o P0. Qed.
Definition keep {A:Set}(f:fact(list bool))(o:term label A):=match f with Plain k p a=>node(New(EmitPlain k))[word p;word a;o]
 |Bound p s d=>node(New EmitBound)[word p;word s;word d;o]|Foreign p a h=>node(New EmitGlobal)[word p;word a;word h;o]|Missing p=>node(New EmitMissing)[word p;o]end.
Lemma kept {A:Set} f fs(b h o:term label A):W.path pos table(ready b h(facts fs)(keep f o))1 1(ready b h(facts(f::fs))o).
Proof. destruct f;apply W.one,W.firing;reflexivity. Qed.
Lemma act_hit {A:Set} k(p a ts t h o:term label A):W.path pos table(run(node(ev(Ev.Action k))[p;a;ts])t h o)1 1(action k p a ts t h o).
Proof. apply W.one,W.firing;destruct k;reflexivity. Qed.
Lemma local_map ds a:at_level(map number ds)(number a)=option_map number(Bnd.lookup ds a).
Proof. unfold at_level,Bnd.lookup;rewrite length_map;destruct(number a<?length ds);[apply nth_error_map|reflexivity]. Qed.
Lemma local_step {A:Set} w ds t h k p a rest(o:term label A):Bnd.represents w ds t->Forall(fun x=>length x=w)ds->length h=w->number h=length ds->length p=w->length a=w->
 exists f n,W.path pos table(run(node(ev(Ev.Action k))[word p;word a;rest])(store t)(word h)o)n n(run rest(store t)(word h)(keep f o))/\
 width w f/\numeric f=row_value(map number ds)k(number p)(Ev.argument k(number a))/\n<=15*w+27.
Proof.
 intros M U H Depth Pp Ap;destruct k.
 1:{destruct(@Bnd.resolve_local unit w ds t h a(var tt)M H Depth Ap)as[n[P0 C]].
   pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Local)[word p;rest;o])Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G.
   unfold Bnd.answer in G;cbn[row_value Ev.argument];rewrite local_map;destruct(Bnd.lookup ds a)as[d|]eqn:Lk;cbn[option_map];
    cbn[Bnd.resolve Bnd.hit Bnd.miss graft place rename sub_graph sub_term map]in G;rewrite !bnd_store,!bnd_word in G.
   + unfold Bnd.lookup in Lk;destruct(Nat.ltb_spec(number a)(length ds))as[In0|In0];try discriminate.
     assert(Wd:length d=w)by(rewrite Forall_forall in U;apply U;eapply nth_error_In;exact Lk).
     assert(Sh:length(increment a)=w)by(apply RadixRAMPaths.inc_width;[exact Ap|pose proof(NetALU.word_range h);rewrite H in H0;lia]).
     exists(Bound p(increment a)d),(1+(n+1));split;[eapply W.link;[apply act_hit|];eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|split;[cbn[width];auto|split;[cbn[numeric];now rewrite increment_value|lia]]].
   + exists(Missing p),(1+(n+1));split;[eapply W.link;[apply act_hit|];eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|split;[exact Pp|split;[reflexivity|lia]]].
 }
 1:{exists(Foreign p a h),(1+((1+2*length h)+1));split;[eapply W.link;[apply act_hit|];eapply W.link;[apply copy|apply W.one,W.firing;reflexivity]|split;[cbn[width];auto|split;[cbn[numeric row_value Ev.argument];now rewrite length_map,Depth|lia]]].
 }
 all:match goal with |-context[node(ev(Ev.Action ?k))_]=>exists(Plain k p a),1 end;split;[apply W.one,W.firing;reflexivity|split;[split;assumption|split;[reflexivity|lia]]]. Qed.
Theorem evaluate {A:Set} w es:Forall(Ev.width w)es->forall ds t h(o:term label A),Bnd.represents w ds t->Forall(fun x=>length x=w)ds->length h=w->number h=length ds->
 guarded w(length ds)(map Ev.read es)->exists ds' t' h' fs n,W.path pos table(run(tape es)(store t)(word h)o)n n(ready(store t')(word h')(facts fs)o)/\
 Bnd.represents w ds' t'/\length h'=w/\number h'=length ds'/\Forall(width w)fs/\
 annotate(map number ds)(map Ev.read es)=(map number ds',map numeric fs)/\n<=(length es+1)*(20*w+34).
Proof.
 intros Es;induction Es as[|e es E Es IH];intros ds t h o M U H Depth Guard.
 - exists ds,t,h,[],1;split;[apply W.one,W.firing;reflexivity|split;[exact M|split;[exact H|split;[exact Depth|split;[constructor|split;[reflexivity|cbn[length];lia]]]]]].
 - destruct e as[k p a|p|].
   + destruct E as[Pp Pa];destruct(@local_step A w ds t h k p a(tape es)o M U H Depth Pp Pa)as[f[n[Pre[Wf[Law C]]]]].
     destruct(IH ds t h(keep f o)M U H Depth Guard)as(d'&m'&h'&fs&j&J&MR&H'&N'&Ws&Eq&Bound).
     exists d',m',h',(f::fs),(n+(j+1));split;[eapply W.link;[exact Pre|];eapply W.link;[exact J|apply kept]|split;[exact MR|split;[exact H'|split;[exact N'|split;[constructor;assumption|split]]]]].
     * cbn[map Ev.read annotate];rewrite Eq;cbn[map];now rewrite Law.
     * cbn[length];lia.
   + cbn[map Ev.read guarded]in Guard;destruct Guard as[Space Safe].
     destruct(@Bnd.push_local unit w ds t h p(var tt)M H Depth E Space)as[n[P0[Mt[Wh[Nh C]]]]].
     set(m:=RadixRAMTrie.write h(Bnd.domain p)t);fold m in P0,Mt.
     pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Next)[tape es;o])Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
       cbn[Bnd.push Bnd.active graft place rename sub_graph sub_term map]in G;rewrite !bnd_store,!bnd_word in G.
     assert(Us:Forall(fun x=>length x=w)(ds++[p]))by(apply Forall_app;split;[exact U|constructor;[exact E|constructor]]).
     assert(L:length(ds++[p])=S(length ds))by(rewrite length_app;cbn;lia).
     destruct(IH(ds++[p])m(increment h)o Mt Us Wh Nh ltac:(now rewrite L))as(d'&m'&h'&fs&j&J&MR&H'&N'&Ws&Eq&Bound).
     exists d',m',h',fs,(1+(n+(1+j)));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|exact J]|split;[exact MR|split;[exact H'|split;[exact N'|split;[exact Ws|split]]]]].
     * cbn[map Ev.read annotate];rewrite map_app in Eq;exact Eq.
     * cbn[length];lia.
   + cbn[map Ev.read guarded]in Guard;destruct Guard as[Nonempty Safe].
     induction ds as[|p ds _] using rev_ind;[cbn[length]in Nonempty;lia|].
     destruct(@Bnd.pop_local unit w ds p t h(var tt)M H Depth)as[n[P0[Mt[Wh[Nh C]]]]].
     pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Next)[tape es;o])Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
       cbn[Bnd.pop Bnd.active graft place rename sub_graph sub_term map]in G;rewrite !bnd_store,!bnd_word in G.
     apply Forall_app in U as[Us _];replace(pred(length(ds++[p])))with(length ds)in Safe by(rewrite length_app;cbn[length];lia).
     destruct(IH ds t(Bits.decrement h)o Mt Us Wh Nh Safe)as(d'&m'&h'&fs&j&J&MR&H'&N'&Ws&Eq&Bound).
     exists d',m',h',fs,(1+(n+(1+j)));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|exact J]|split;[exact MR|split;[exact H'|split;[exact N'|split;[exact Ws|split]]]]].
     * cbn[map Ev.read annotate];rewrite map_app,removelast_app by discriminate;cbn[map removelast];now rewrite app_nil_r.
     * cbn[length];lia. Qed.
Lemma source_rules x y:table(src x)(src y)=option_map(place src)(RadixRAMBuild.table x y).
Proof. unfold src;rewrite bnd_rules,Bnd.cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited,RadixRAMLiteral.child_rules,RadixRAMChild.inherited;
 destruct(RadixRAMBuild.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma source_word {A D:Set} k(f:A->term label D):sub_term f(rename src(@RadixRAMBuild.word A k))=word k.
Proof. unfold RadixRAMBuild.word;word_proof k. Qed.
Lemma zeros {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(src(RadixRAMBuild.New RadixRAMBuild.Zero))[o]))(1+2*length k)(1+2*length k)
 (equation(node(src(RadixRAMBuild.New RadixRAMBuild.Zeroed))[word k;word(repeat false(length k))])o).
Proof. pose proof(@RadixRAMBuild.zeros unit k(var tt))as P0.
 pose proof(@W.transferred _ _ _ _ src(fun _:unit=>o)RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)source_rules _ _ _ _ P0)as G;
 cbn[RadixRAMBuild.zeroed graft place rename sub_graph sub_term map]in G;now rewrite !source_word in G. Qed.
Lemma ev_tape {A D:Set} es(f:A->term label D):sub_term f(rename Old(@Ev.tape A es(node(Ev.New Ev.Empty)[])))=tape es.
Proof. induction es as[|[k p a|p|]es IH];cbn[Ev.tape tape rename sub_term map];rewrite ?IH,?ev_word;reflexivity. Qed.
Lemma event_count t:length(Ev.events t)<=3*Ev.size_ t.
Proof. induction t as[s|s l IH|s l IH r JH];cbn[Ev.events Ev.size_];rewrite ?length_app;try destruct(Ev.binds(Ev.pc s));cbn[length];rewrite ?length_app;cbn[length];lia. Qed.
Definition file_facts xs p f:=snd(annotate[](Ev.events(Ev.file_plan xs p f))).
Theorem resolved_file {A:Set} w rs t f p(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->
 placed(map I.decoded rs)(number p)(library_node f)->exists env h fs n,W.path pos table(start(store t)(word p)o)n n(resolved(store t)(store env)(word h)(facts fs)o)/\
 Bnd.represents w [] env/\length h=w/\number h=0/\Forall(width w)fs/\map numeric fs=file_facts(map I.decoded rs)(number p)f/\
 n<=(nodes(library_node f)+1)*(180*w+310).
Proof.
 intros M U Size Pp Loc;pose proof(@located_size _ _ _ Loc)as Lim;rewrite length_map in Lim.
 set(q:=Ev.file_plan(map I.decoded rs)(number p)f);assert(Count:Ev.size_ q<=nodes(library_node f))by apply Ev.file_count.
 destruct(@Ev.file_schedule unit w rs t f p(node(Ev.New Ev.Empty)[])(var tt)M U Size Pp Loc)as(es&i&Plan&Us&Law&Ip).
 change(map Ev.read es=Ev.events q)in Law;set(z:=repeat false(length p));set(k:=node(New Init)[word z;o]).
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>k)Ev.pos pos Ev.table table(fun _=>eq_refl)inherited _ _ _ _ Plan)as G.
 cbn[Ev.visit Ev.emitted graft place rename sub_graph sub_term map]in G;rewrite !ev_word,!ev_store,ev_tape in G.
 assert(Safe:guarded w 0(map Ev.read es))by(pose proof(@guards w q 0 [] ltac:(lia) I)as G0;rewrite app_nil_r in G0;rewrite Law;exact G0).
 assert(Lz:length z=w)by(unfold z;now rewrite repeat_length,Pp).
 assert(Nz:number z=0)by(apply RadixRAMBuild.initial_zero).
 destruct(@evaluate A w es Us[]RadixRAMTrie.Empty z(node(New Seal)[store t;o])(Bnd.empty_scope w)(Forall_nil _)Lz Nz Safe)as(ds&env&h&fs&j&Go&State&Wh&Nh&Ws&Ans&Jp).
 cbn[map]in Ans;rewrite Law in Ans;assert(F:fst(annotate[](Ev.events q))=[])by(rewrite <-(app_nil_r(Ev.events q)),balanced;reflexivity).
 rewrite Ans in F;cbn[fst]in F;destruct ds as[|d ds];try discriminate;cbn[length]in Nh.
 exists env,h,fs,((1+2*length p)+(1+(i+(1+(j+1)))));split.
 - eapply W.link;[apply zeros|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|].
   eapply W.link;[exact Go|apply W.one,W.firing;reflexivity].
 - split;[exact State|split;[exact Wh|split;[exact Nh|split;[exact Ws|split]]]].
   + change(map numeric fs=snd(annotate[](Ev.events q)));now rewrite Ans.
   + pose proof(@event_count q)as L;rewrite <-Law,length_map in L;nia. Qed.
Definition controls:=[Loop;Next;Local;Global;EmitBound;EmitMissing;EmitGlobal;FNil;FBound;FMissing;FGlobal;Ready;Prepare;Init;Seal;Resolved]++flat_map(fun k=>[EmitPlain k;FPlain k])P.kinds.
Definition labels:=map Old Ev.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,Ev.finite_signature|right;apply in_map];destruct c;try destruct k;cbn;tauto. Qed.
Print Assumptions resolved_file.
Print Assumptions evaluate.
Print Assumptions signature.
Print Assumptions finite_signature.
