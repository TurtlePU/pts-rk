From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative Intervals Streaming.
From PTSrk.ExplicitPTS.research Require RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive control:Set:=Take|Normal|HoleStart(s:R.small)|HoleReturn(s:R.small)|Select(k:RadixRAMIndex.condition)(s:R.small)
 |Failed(s:R.small)|Compare(s:R.small)(m:RadixRAMToken.relation)|Save(s:R.small)|Head(s:R.small)(ok:bool)
 |Tail|Restore(s:R.small)|Done(b:bool)|Expect|CheckEnd(b:bool)|Verdict(b:bool).
Inductive label:Set:=Old(s:RadixRAMPrefix.label)|New(c:control).
Definition cgate s:=Old(RadixRAMPrefix.cgate s).
Definition drop s:=Old(RadixRAMPrefix.drop s).
Definition tk s:=Old(RadixRAMPrefix.tk s).
Definition num s:=Old(RadixRAMPrefix.num s).
Definition row s:=Old(RadixRAMPrefix.row s).
Definition pre s:=Old(RadixRAMPrefix.New s).
Definition pos k:=match k with Old s=>RadixRAMPrefix.pos s|New(Head _ _)|New(Done _)|New(Verdict _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMPrefix.aux s|New Expect=>1|New Tail=>2|New Normal|New(HoleReturn _)|New(Restore _)=>3
 |New Take|New(Done _)|New(Verdict _)|New(CheckEnd _)=>4|New(Head _ _)|New(Failed _)=>5|New(HoleStart _)|New(Select _ _)|New(Save _)=>6|New(Compare _ _)=>8 end.
Definition word {A:Set} k:=rename Old(@RadixRAMPrefix.word A k).
Fixpoint entries {A:Set}(xs:list I.entry):term label A:=match xs with []=>node(cgate RadixRAMCursor.ListEnd)[]|((s,a),d)::ys=>node(cgate(RadixRAMCursor.ListCons s))[word a;word d;entries ys]end.
Definition run {A:Set} l arg r j(o:term label A):=equation l(node(New Take)[arg;r;j;o]).
Definition done {A:Set} b l arg r j(o:term label A):=equation(node(New(Done b))[l;arg;r;j])o.
Definition head {A:Set} s b a d arg r j(o:term label A):=equation(node(New(Head s b))[a;d;arg;r;j])o.
Definition normalized {A:Set} s a d j(o:term label A):=equation a(node(row Rows.Copy)[node(tk(RadixRAMToken.Clone RadixRAMIndex.Body s))[d;j;o]]).
Definition prepare {A:Set} s a d arg r j(o:term label A):=normalized s a d j(node(New Normal)[arg;r;o]).
Definition prefix {A:Set} arg r d(o:term label A):=equation arg(node(pre RadixRAMPrefix.Take)[r;d;o]).
Definition digits {A:Set} x y(o:term label A):=equation x(node(num(Bits.EQ true))[y;node(tk RadixRAMToken.DropValue)[o]]).
Definition check {A:Set} k x y(o:term label A):=match k with RadixRAMToken.Digits=>digits x y o
 |RadixRAMToken.ZeroL=>equation y(node(drop RadixRAMChild.Discard)[node(tk RadixRAMToken.UseZero)[x;o]])
 |RadixRAMToken.ZeroR=>equation x(node(drop RadixRAMChild.Discard)[node(tk RadixRAMToken.UseZero)[y;o]])
 |RadixRAMToken.Constant b=>equation x(node(drop RadixRAMChild.Discard)[node(tk(RadixRAMToken.DropRight b))[y;o]])end.
Definition branch {A:Set} k s v a d j arg r(o:term label A):=match k with
 |RadixRAMIndex.Hole=>equation v(node(drop RadixRAMChild.Discard)[node(New(HoleStart s))[a;d;j;arg;r;o]])
 |_=>equation r(node(New(Select k s))[v;a;d;j;arg;o])end.
Definition resume {A:Set} s b a d arg r j l(o:term label A):=if b:bool then run l arg r j(node(New(Restore s))[a;d;o])
 else done false(node(cgate(RadixRAMCursor.ListCons s))[a;d;l])arg r j o.
Definition verdict {A:Set} b l arg r j(o:term label A):=equation(node(New(Verdict b))[l;arg;r;j])o.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Take,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.ListEnd))))=>Some(done true(node(cgate RadixRAMCursor.ListEnd)[])(v 0) (v 1) (v 2) (v 3))
 |Take,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New (RadixRAMCursor.ListCons s)))))=>Some(prepare s (v 0) (v 1) (v 3) (v 4) (v 5)(node(New Tail)[(v 2);(v 6)]))
 |Normal,Old(RadixRAMPrefix.Old(RadixRAMToken.New (RadixRAMToken.Normalized k s)))=>Some(branch k s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
 |HoleStart s,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))=>Some(prefix (v 3) (v 4) (v 1)(node(New(HoleReturn s))[(v 0);(v 2);(v 5)]))
 |HoleReturn s,Old(RadixRAMPrefix.New(RadixRAMPrefix.Done b))=>Some(head s b (v 3) (v 2) (v 0) (v 1) (v 4) (v 5))
 |Select k s,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.ListEnd))))=>Some(equation (v 0)(node(drop RadixRAMChild.Discard)[node(New(Failed s))[(v 1);(v 2);(v 3);(v 4);(v 5)]]))
 |Failed s,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))=>Some(head s false (v 0) (v 1) (v 3)(node(cgate RadixRAMCursor.ListEnd)[])(v 2) (v 4))
 |Select k s,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New (RadixRAMCursor.ListCons t)))))=>Some(equation (v 1)(node(drop RadixRAMChild.Discard)[node(New(Compare s (RadixRAMPrefix.policy k s t)))[(v 3);(v 0);(v 4);(v 5);(v 6);(v 7);(v 2);(v 8)]]))
 |Compare s m,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))=>Some(check m(v 0) (v 1)(node(New(Save s))[(v 2);(v 3);(v 5);(v 6);(v 4);(v 7)]))
 |Save s,Old(RadixRAMPrefix.Old(RadixRAMToken.New (RadixRAMToken.Answer b)))=>Some(head s b (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
 |Tail,New(Head s b)=>Some(resume s b (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
 |Restore s,New(Done b)=>Some(done b(node(cgate(RadixRAMCursor.ListCons s))[(v 4);(v 5);(v 0)])(v 1) (v 2) (v 3) (v 6))
 |Expect,New(Done b)=>Some(equation (v 2)(node(New(CheckEnd b))[(v 0);(v 1);(v 3);(v 4)]))
 |CheckEnd b,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.ListEnd))))=>Some(verdict b (v 0) (v 1)(node(cgate RadixRAMCursor.ListEnd)[])(v 2) (v 3))
 |CheckEnd b,Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New (RadixRAMCursor.ListCons s)))))=>Some(verdict false (v 3) (v 4)(node(cgate(RadixRAMCursor.ListCons s))[(v 0);(v 1);(v 2)])(v 5) (v 6))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMPrefix.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMPrefix.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x|x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMPrefix.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMToken.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
 all:try solve[destruct m;reflexivity].
 all:repeat match goal with b:bool|-_=>destruct b|k:RadixRAMIndex.condition|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMPrefix.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMPrefix.pos pos RadixRAMPrefix.aux aux RadixRAMPrefix.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMPrefix.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMPrefix.word A k))=word k.
Proof. unfold word,RadixRAMPrefix.word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma sub_entries {A D:Set} xs(f:A->term label D):sub_term f(rename Old(@RadixRAMPrefix.entries A xs))=entries xs.
Proof. induction xs as[|[[s a]d]xs IH];[reflexivity|cbn[RadixRAMPrefix.entries rename sub_term map];now rewrite !sub_word,IH]. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(drop RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMPrefix.erase unit bs(var tt))as P;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMPrefix.pos pos RadixRAMPrefix.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma normalized_cell {A:Set} w s x d j(o:term label A):length x=w->length d=w->length j=w->
 exists k v n,W.path pos table(normalized s(word x)(word d)(word j)o)n n(equation(node(tk(RadixRAMToken.Normalized k s))[word v;word x;word d;word j])o)/\
 length v=w/\RadixRAMToken.normalized w s k v RadixRAMIndex.Body x d j/\n<=11*w+15.
Proof. intros La Ld Lj;destruct(@RadixRAMPrefix.normalize_cell unit RadixRAMIndex.Body w s x d j(var tt) La Ld Lj)as[k[v[n[P[L[Law C]]]]]];exists k,v,n;split;[|auto].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMPrefix.pos pos RadixRAMPrefix.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMPrefix.normalize graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma compare_value {A:Set} mode a b(o:term label A):exists d,W.path pos table(check mode(word a)(word b)o)d d(equation(node(tk(RadixRAMToken.Answer(RadixRAMToken.compare mode(number a)(number b))))[])o)/\d<=4*(length a+length b)+8.
Proof. destruct(@RadixRAMPrefix.compare_value unit mode a b(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMPrefix.pos pos RadixRAMPrefix.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 destruct mode;cbn[RadixRAMPrefix.check RadixRAMPrefix.digits graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma borrowed {A:Set} w arg r j(o:term label A):Forall(I.uniform w)arg->Forall(I.uniform w)r->length j=w->
 exists ok z n,RadixRAMPrefix.strip(RadixRAMPrefix.shifted j arg)r=(ok,z)/\
 W.path pos table(prefix(entries arg)(entries r)(word j)o)n n(equation(node(pre(RadixRAMPrefix.Done ok))[entries arg;entries z;word j])o)/\
 n<=(length r-length z+1)*(20*w+34).
Proof. intros G R J;pose proof(@RadixRAMPrefix.prefix unit w arg G r j(var tt)R J)as Prior;destruct(RadixRAMPrefix.strip _ _)as[ok z]eqn:Strip;destruct Prior as[n[P C]].
 exists ok,z,n;split;[reflexivity|split;[|exact C]];pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMPrefix.pos pos RadixRAMPrefix.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMPrefix.run RadixRAMPrefix.done graft place rename sub_graph sub_term map]in Run;now rewrite !sub_entries,!sub_word in Run. Qed.
Lemma bridge {A:Set} k s(v a d j arg r o:term label A):W.path pos table(equation(node(tk(RadixRAMToken.Normalized k s))[v;a;d;j])(node(New Normal)[arg;r;o]))1 1(branch k s v a d j arg r o).
Proof. apply W.one,W.firing;destruct k;reflexivity. Qed.
Lemma test_bridge {A:Set} k s t(v b a d j arg ys o:term label A):W.path pos table
 (equation(node(drop RadixRAMChild.Gone)[])(node(New(Compare s (RadixRAMPrefix.policy k s t)))[v;b;a;d;j;arg;ys;o]))1 1
 (check (RadixRAMPrefix.policy k s t)v b(node(New(Save s))[a;d;arg;ys;j;o])).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(drop RadixRAMChild.Gone)[])[v;b;a;d;j;arg;ys;o])
 (check(RadixRAMPrefix.policy k s t)(var 0)(var 1)(node(New(Save s))[var 2;var 3;var 5;var 6;var 4;var 7])))=
 Some(check(RadixRAMPrefix.policy k s t)v b(node(New(Save s))[a;d;arg;ys;j;o])));destruct(RadixRAMPrefix.policy k s t);reflexivity. Qed.
Lemma literal {A:Set} w k u s v a d j arg ys(o:term label A):length v=w->Forall(I.uniform w)ys->k<>RadixRAMIndex.Hole->
 (forall t b,length b=w->RadixRAMToken.compare(RadixRAMPrefix.policy k s t)(number v)(number b)=RadixRAMPrefix.same_token u(RadixRAMCursor.content t b))->
 let '(ok,z):=RadixRAMPrefix.strip[u]ys in exists n,W.path pos table(branch k s(word v)a d j arg(entries ys)o)n n(head s ok a d arg(entries z)j o)/\n<=10*w+15.
Proof. intros V U Kind Read;assert(Start:branch k s(word v)a d j arg(entries ys)o=equation(entries ys)(node(New(Select k s))[word v;a;d;j;arg;o]))by(destruct k;congruence||reflexivity);rewrite Start.
 destruct ys as[|[[t b]h]ys].
 - exists(1+((1+length v)+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]|lia].
 - inversion U as[|x l Good All];subst x l;destruct Good as[B H];cbn[fst snd]in B,H.
   destruct(@compare_value A(RadixRAMPrefix.policy k s t)v b(node(New(Save s))[a;d;arg;entries ys;j;o]))as[f[P C]];rewrite (Read t b B)in P.
   cbn[RadixRAMPrefix.strip RadixRAMPrefix.payload RadixRAMCursor.observe fst];destruct(RadixRAMPrefix.same_token u(RadixRAMCursor.content t b))eqn:E;
   exists(1+((1+length h)+(1+(f+1))));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];eapply W.link;[apply (@test_bridge A k s t)|];eapply W.link;[exact P|apply W.one,W.firing;reflexivity]|lia| |lia].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];eapply W.link;[apply (@test_bridge A k s t)|];eapply W.link;[exact P|apply W.one,W.firing;reflexivity].
Qed.
Definition expanded arg (x:I.entry):=Streaming.expansion(map RadixRAMCursor.observe arg)(RadixRAMCursor.observe x).
Lemma gap_expansion arg s a d j:RadixRAMToken.meaning RadixRAMIndex.Body(number j)(RadixRAMCursor.content s a,number d)=None->
 expanded arg(s,a,d)=RadixRAMPrefix.shifted d arg.
Proof. unfold RadixRAMToken.meaning,expanded,Streaming.expansion,RadixRAMPrefix.shifted;cbn[RadixRAMCursor.observe];
 destruct(RadixRAMCursor.content s a);cbn[Streaming.instruction];try discriminate;destruct(k?=number d);try discriminate;intro;apply map_map. Qed.
Lemma single_expansion arg s a d j u:RadixRAMToken.meaning RadixRAMIndex.Body(number j)(RadixRAMCursor.content s a,number d)=Some u->
 expanded arg(s,a,d)=[u].
Proof. unfold RadixRAMToken.meaning,expanded,Streaming.expansion;cbn[RadixRAMCursor.observe];destruct(Streaming.instruction _);intros H;congruence. Qed.
Theorem one_cell {A:Set} w s a d arg ys j(o:term label A):length a=w->length d=w->length j=w->Forall(I.uniform w)arg->Forall(I.uniform w)ys->
 exists ok z n,RadixRAMPrefix.strip(expanded arg(s,a,d))ys=(ok,z)/\
 W.path pos table(prepare s(word a)(word d)(entries arg)(entries ys)(word j)o)n n(head s ok(word a)(word d)(entries arg)(entries z)(word j)o)/\
 n<=(length ys-length z+1)*(34*w+60).
Proof. intros A1 D J Arg Y;destruct(@normalized_cell A w s a d j(node(New Normal)[entries arg;entries ys;o]) A1 D J)as[k[v[f[P[Wv[Law C]]]]]].
 destruct k.
 - cbn[RadixRAMToken.normalized]in Law;rewrite (@single_expansion arg s a d j _ Law).
   pose proof(@literal A w RadixRAMIndex.Number (RadixRAMCursor.content s v)s v(word a)(word d)(word j)(entries arg)ys o Wv Y ltac:(discriminate)
   ltac:(intros t b B;apply Bool.eq_true_iff_eq;rewrite RadixRAMPrefix.same_spec;unfold RadixRAMPrefix.policy,RadixRAMPrefix.select_mode,RadixRAMPrefix.relation;rewrite RadixRAMToken.compare_exact,!RadixRAMToken.classified;tauto))as Close.
   pose proof(RadixRAMPrefix.strip_size[RadixRAMCursor.content s v]ys)as Len;destruct(RadixRAMPrefix.strip _ _)as[ok z]eqn:At;cbn[snd]in Len;destruct Close as[n[Run Cn]].
   exists ok,z,(f+(1+n));split;[reflexivity|split;[eapply W.link;[exact P|];eapply W.link;[apply bridge|exact Run]|nia]].
 - cbn[RadixRAMToken.normalized]in Law;rewrite(@gap_expansion arg s a d j Law).
   destruct(@borrowed A w arg ys d(node(New(HoleReturn s))[word a;word j;o]) Arg Y D)as[ok[z[n[Strip[Run Cn]]]]].
   exists ok,z,(f+(1+((1+length v)+(1+(n+1)))));split;[exact Strip|split;[|nia]].
   eapply W.link;[exact P|];eapply W.link;[apply bridge|];eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
 - destruct Law as[i[Meaning Too]];rewrite(@single_expansion arg s a d j _ Meaning).
   pose proof(@literal A w RadixRAMIndex.Overflow(index_token i)s v(word a)(word d)(word j)(entries arg)ys o Wv Y ltac:(discriminate)
    ltac:(intros t b B;apply Bool.eq_true_iff_eq;rewrite RadixRAMPrefix.same_spec;pose proof(@RadixRAMPrefix.too_large w i t b Too B);cbn[RadixRAMPrefix.policy RadixRAMPrefix.select_mode RadixRAMToken.compare];intuition congruence))as Close.
   pose proof(RadixRAMPrefix.strip_size[index_token i]ys)as Len;destruct(RadixRAMPrefix.strip _ _)as[ok z]eqn:At;cbn[snd]in Len;destruct Close as[n[Run Cn]].
   exists ok,z,(f+(1+n));split;[reflexivity|split;[eapply W.link;[exact P|];eapply W.link;[apply bridge|exact Run]|nia]].
Qed.
Lemma remaining {P:I.entry->Prop} ts:forall ys,Forall P ys->Forall P(snd(RadixRAMPrefix.strip ts ys)).
Proof. induction ts;intros ys U;destruct ys as[|y ys];cbn[RadixRAMPrefix.strip snd];auto;inversion U;destruct(RadixRAMPrefix.same_token a(RadixRAMPrefix.payload y));cbn[snd];auto. Qed.
Lemma tail_hit {A:Set} s b(a d arg r j l o:term label A):W.path pos table(head s b a d arg r j(node(New Tail)[l;o]))1 1(resume s b a d arg r j l o).
Proof. apply W.one,W.firing;destruct b;reflexivity. Qed.
Theorem body {A:Set} w arg j:Forall(I.uniform w)arg->length j=w->forall xs ys(o:term label A),Forall(I.uniform w)xs->Forall(I.uniform w)ys->
 exists ok z n,RadixRAMPrefix.strip(flat_map(expanded arg)xs)ys=(ok,z)/\
 W.path pos table(run(entries xs)(entries arg)(entries ys)(word j)o)n n(done ok(entries xs)(entries arg)(entries z)(word j)o)/\
 n<=(length xs+(length ys-length z)+1)*(38*w+66).
Proof.
 intros Arg J xs;induction xs as[|[[s a]d]xs IH];intros ys o X Y.
 - exists true,ys,1;split;[reflexivity|split;[apply W.one,W.firing;reflexivity|cbn[length];nia]].
 - inversion X as[|x l Good All];subst x l;destruct Good as[La Ld];cbn[fst snd]in La,Ld.
   destruct(@one_cell A w s a d arg ys j(node(New Tail)[entries xs;o]) La Ld J Arg Y)as[yes[z[f[At[P C]]]]].
   cbn[flat_map];rewrite RadixRAMPrefix.strip_append,At.
   pose proof(RadixRAMPrefix.strip_size(expanded arg(s,a,d))ys)as Len;pose proof(@remaining (I.uniform w)(expanded arg(s,a,d))ys Y)as Z;rewrite At in Len,Z;cbn[snd]in Len,Z.
   destruct yes.
   + destruct(IH z(node(New(Restore s))[word a;word d;o]) All Z)as[b[r[g[Out[Run Cost]]]]];pose proof(RadixRAMPrefix.strip_size(flat_map(expanded arg)xs)z)as LenR;rewrite Out in LenR;cbn[snd]in LenR.
     exists b,r,(1+(f+(1+(g+1))));split;[exact Out|split].
     * eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|];eapply W.link;[apply tail_hit|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
     * cbn[length];replace(length ys-length r)with((length ys-length z)+(length z-length r))by lia;nia.
   + exists false,z,(1+(f+1));split;[reflexivity|split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|apply W.one,W.firing;reflexivity]|cbn[length];nia]].
Qed.
Definition emptyb {Z:Type}(xs:list Z):=match xs with []=>true|_=>false end.
Lemma exact_strip ts ys b z:RadixRAMPrefix.strip ts ys=(b,z)->(b&&emptyb z=true<->ts=map RadixRAMPrefix.payload ys).
Proof. intro H;split.
 - intros OK;apply andb_true_iff in OK as[-> E];destruct z;try discriminate;pose proof(@RadixRAMPrefix.strip_success ts ys [] H)as Law;cbn[map]in Law;now rewrite app_nil_r in Law.
 - intros E;assert(M:map RadixRAMPrefix.payload ys=ts++[])by(rewrite <-E,app_nil_r;reflexivity).
   destruct(RadixRAMPrefix.strip_complete ts ys [] M)as[z'[K Nil]];rewrite H in K;injection K as -> ->;destruct z';try discriminate;reflexivity.
Qed.
Lemma finished {A:Set} b l arg z j(o:term label A):W.path pos table(done b l arg(entries z)j(node(New Expect)[o]))2 2(verdict(b&&emptyb z)l arg(entries z)j o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|];destruct z as[|[[s u]h]z],b;apply W.one,W.firing;reflexivity. Qed.
Theorem compare_buffer {A:Set} w xs arg ys j(o:term label A):Forall(I.uniform w)xs->Forall(I.uniform w)arg->Forall(I.uniform w)ys->length j=w->
 exists b z n,W.path pos table(run(entries xs)(entries arg)(entries ys)(word j)(node(New Expect)[o]))n n(verdict b(entries xs)(entries arg)(entries z)(word j)o)/\
 (b=true<->flat_map(expanded arg)xs=map RadixRAMPrefix.payload ys)/\Forall(I.uniform w)z/\length z<=length ys/\n<=(length xs+length ys+1)*(38*w+68).
Proof. intros X Arg Y J;destruct(@body A w arg j Arg J xs ys(node(New Expect)[o]) X Y)as[ok[z[n[Strip[P C]]]]].
 pose proof(@remaining (I.uniform w)(flat_map(expanded arg)xs)ys Y)as U;pose proof(RadixRAMPrefix.strip_size(flat_map(expanded arg)xs)ys)as Len;rewrite Strip in U,Len;cbn[snd]in U,Len.
 exists(ok&&emptyb z),z,(n+2);split;[eapply W.link;[exact P|apply finished]|split;[apply exact_strip,Strip|split;[exact U|split;[exact Len|nia]]]]. Qed.
Lemma flat_precompose {A B C:Type} (f:B->list C)(g:A->B)(xs:list A):flat_map f(map g xs)=flat_map(fun x=>f(g x))xs.
Proof. induction xs;cbn;congruence. Qed.
Theorem contracted_buffer {A:Set} w xs arg ys j b v t(o:term label A):
 Forall(I.uniform w)xs->Forall(I.uniform w)arg->Forall(I.uniform w)ys->length j=w->
 map RadixRAMCursor.observe xs=Streaming.annotate 0 b->map RadixRAMCursor.observe arg=Streaming.annotate 0 v->map RadixRAMCursor.observe ys=Streaming.annotate 0 t->
 exists yes z n,W.path pos table(run(entries xs)(entries arg)(entries ys)(word j)(node(New Expect)[o]))n n(verdict yes(entries xs)(entries arg)(entries z)(word j)o)/\
 (yes=true<->ClosedTarget.substitute 0 v b=t)/\Forall(I.uniform w)z/\length z<=length ys/\n<=(length xs+length ys+1)*(38*w+68).
Proof. intros X Arg Y J B V T0;destruct(@compare_buffer A w xs arg ys j o X Arg Y J)as[yes[z[n[P[Law C]]]]];exists yes,z,n;split;[exact P|split;[|exact C]].
 rewrite Law;unfold expanded;rewrite V;replace(flat_map(fun x=>expansion(annotate 0 v)(RadixRAMCursor.observe x))xs)with(flat_map(expansion(annotate 0 v))(map RadixRAMCursor.observe xs))by(first[apply flat_precompose|symmetry;apply flat_precompose]).
 unfold RadixRAMPrefix.payload;rewrite <-(map_map RadixRAMCursor.observe fst _),T0,B,substitution_stream.
 assert(Proj:forall x k,map fst(annotate k x)=Intervals.prefix x).
 { induction x;intros k0;cbn[annotate Intervals.prefix map fst];try reflexivity;now rewrite map_app,IHx1,IHx2. }
 rewrite Proj;split;[apply Intervals.prefix_inj|now intros ->]. Qed.
Definition controls:=[Take;Normal;Tail;Done false;Done true;Expect;CheckEnd false;CheckEnd true;Verdict false;Verdict true]++
 flat_map(fun s=>[HoleStart s;HoleReturn s;Failed s;Save s;Head s false;Head s true;Restore s]++
 (map(Compare s)RadixRAMPrefix.modes++map(fun k=>Select k s)
   [RadixRAMIndex.Number;RadixRAMIndex.Hole;RadixRAMIndex.Overflow]))R.smalls.
Definition labels:=map Old RadixRAMPrefix.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMPrefix.finite_signature|right;apply in_map];unfold controls;
 apply in_or_app;destruct c;try solve[left;try destruct b;cbn;tauto].
 all:right;apply in_flat_map;exists s;split;[apply R.all_small|apply in_or_app];try solve[left;try destruct ok;cbn;tauto].
 all:right;apply in_or_app;first[left;apply in_map,RadixRAMPrefix.all_modes|right;destruct k;cbn;tauto].
Qed.
Print Assumptions body.
Print Assumptions contracted_buffer.
Print Assumptions signature.
Print Assumptions finite_signature.
