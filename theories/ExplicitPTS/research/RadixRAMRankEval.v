From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Rk:=RadixRAMRankAccess. Module Rw:=RadixRAMRankWords. Module H:=RadixRAMHeads. Module Bank:=RadixRAMSourceBank. Module V:=RadixRAMSource. Module D:=RadixRAMStatements. Module Q:=RadixRAMScopeRun. Module Evt:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings. Module L:=RadixRAMLocal.
Definition addr(x:base):=match x with raw_at p|erased_at p=>p|known_rank r=>0 end.
Definition terminal rs v:=match v with literal(single(known_rank r))=>Some r|literal(single x)|weakened _ x=>Rk.raw_rank rs(addr x)
 |applied x y=>Rk.beta_rank rs(addr x)(addr y)|_=>None end.
Definition live n v:Prop:=match v with literal(single(known_rank _))=>True|literal(single x)|weakened _ x=>addr x<n
 |applied x y=>addr x<n/\addr y<n|_=>True end.
Inductive plan:=Tip(p:nat)|Fork(p:nat)(l r:plan).
Definition root(t:plan):=match t with Tip p|Fork p _ _=>p end.
Fixpoint mass t:=match t with Tip _=>1|Fork _ l r=>S(mass l+mass r)end.
Fixpoint score rs(src:nat->view)t:=match t with Tip p=>terminal rs(src p)|Fork _ l r=>Rw.answer(score rs src l)(score rs src r)end.
Fixpoint proper rs src t:=root t<length rs/\match t with Tip p=>src p<>component_rank p/\live(length rs)(src p)
 |Fork p l r=>src p=component_rank p/\root l=child(map I.decoded rs)p 0/\root r=child(map I.decoded rs)p 1/\proper rs src l/\proper rs src r end.
Fixpoint covered (sites:list nat)t:=In(root t)sites/\match t with Tip _=>True|Fork _ l r=>covered sites l/\covered sites r end.
Definition location p k (bs:list bool):=length bs=k/\number bs=p.
Definition bounded w r:=forall v,r=Some v->v<2^w.
Lemma raw_bound w rs p:Forall(I.uniform w)rs->bounded w(Rk.raw_rank rs p).
Proof. intros U v;unfold Rk.raw_rank,H.head_at;destruct(H.at_pos rs p)as[k a]eqn:At;destruct k;cbn[H.abstract rank_of];try destruct(number a=?0);try discriminate;intro E0;injection E0 as <-;
 pose proof(NetALU.word_range a)as C;rewrite (@Rk.row_width w rs p H.Sort a U At ltac:(discriminate))in C;exact C. Qed.
Lemma beta_bound w rs p a:Forall(I.uniform w)rs->bounded w(Rk.beta_rank rs p a).
Proof. intro U;unfold Rk.beta_rank;destruct(H.head_at rs p)eqn:X;[pose proof(@raw_bound w rs p U)as H0;unfold Rk.raw_rank in H0;now rewrite X in H0|now apply raw_bound|intros ??;discriminate]. Qed.
Lemma leaf_bounds w rs d p:Forall(I.uniform w)rs->bounded w(terminal rs(V.read_desc p d)).
Proof. intro U;destruct d as[[]x y];cbn[V.read_desc V.shape V.first V.second terminal addr];try solve[intros ??;discriminate];auto using raw_bound,beta_bound.
 intros v Eq0;injection Eq0 as <-;pose proof(Nat.pow_nonzero 2 w ltac:(lia));lia. Qed.
Lemma raw_bits_bound w f t rs sites:Forall(I.uniform w)rs->Bank.represents w f t->(forall k,length k=w->Bank.occupied k t<->In(number k)sites)->
 forall k p,location p w k->In p sites->bounded w(terminal rs(f p)).
Proof.
 intros U Bank0 Present k p[W <-]In0;apply(proj2(Present k W))in In0 as[v Val];pose proof(proj2(Bank.reads Bank0 k W Val))as Eq0;rewrite <-Eq0;now apply leaf_bounds. Qed.
Inductive control:Set:=Save|Reply|Record|Resume|FromHead|Finish|Packed|First|Second|Last|Left|Right|Ranked.
Inductive label:Set:=Old(s:Rk.label)|New(c:control).
Definition vlib s:=Old(Rk.Old(Rw.Old(H.Old(Bank.Old s)))).
Definition bnd s:=Old(Rk.bnd s).
Definition gate x:=bnd(Bnd.gate x).
Definition hop c:=Old(Rk.hop c).
Definition row c:=vlib(V.row c).
Definition rword c:=Old(Rk.Old(Rw.New c)).
Definition loc c:=vlib(V.loc(L.New c)).
Definition word {A:Set} x:=rename Old(@Rk.word A x).
Definition store {A:Set} t:=rename bnd(@Bnd.store A t).
Definition val {A:Set} x:=rename bnd(@Bnd.val A x).
Definition rank {A:Set}(r:option(list bool)):term label A:=match r with None=>node(rword Rw.Absent)[]|Some v=>node(rword Rw.Value)[word v]end.
Definition init_fields {A:Set}:=rename vlib(@V.schedule A V.LambdaField).
Definition fields {A:Set} ls:=rename vlib(@V.fields A ls).
Definition pos k:=match k with Old s=>Rk.pos s|New Ranked=>true|_=>false end.
Definition aux k:=match k with Old s=>Rk.aux s|New Resume|New Left|New Right=>2|New FromHead|New Packed=>3|New Save|New Reply|New Finish|New First|New Ranked=>4|New Record|New Second=>5|New Last=>6 end.
Definition task(A:Set):Type:=(term label A*term label A)%type.
Definition act {A:Set}(x:task A):=equation(fst x)(snd x).
Definition before {A:Set} k(x:task A):task A:=(k,node(hop RadixRAMChild.Discard)[node(New Resume)[fst x;snd x]]).
Definition run {A:Set} m src heads p(o:term label A):=equation p(node(row Rows.Copy)[node(New Save)[m;src;heads;o]]).
Definition done {A:Set} m src heads r(o:term label A):task A:=(node(New Ranked)[m;src;heads;r],o).
Definition inspect {A:Set} beta heads p arg(o:term label A):task A:=(heads,node(gate RadixRAMTrie.Read)[p;node(Old(Rk.New(Rk.Take beta)))[arg;o]]).
Definition collect {A:Set} m p(o:term label A):task A:=(init_fields,node(loc L.Each)[m;p;o]).
Definition dispatch {A:Set} k m src heads p x y(o:term label A):task A:=let ret:=node(New FromHead)[m;src;o]in match k with
 |V.ZeroRank=>before x(before y(p,node(rword(Rw.Extend true))[node(New Finish)[m;src;heads;o]]))
 |V.Component=>before x(before y(collect m p(node(New Packed)[src;heads;o])))
 |V.Local|V.Global=>before p(before x(inspect false heads y(word[])ret))
 |V.Applied=>before p(inspect true heads x y ret)
 |V.Erased=>before p(before y(inspect false heads x(word[])ret))
 |_=>before p(before x(before y(done m src heads(rank None)o)))end.
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |Save,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))))))))))))))))=>Some(equation(v 3)(node(gate RadixRAMTrie.Read)[v 0;node(New Reply)[v 2;v 4;v 1;v 5]]))
 |Reply,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply))))))))))))))))))))))))))=>Some(equation(v 1)(node(New Record)[v 2;v 0;v 3;v 4;v 5]))
 |Record,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s)))))))))))))))))))))))))))=>Some(act(dispatch(Bank.decode s)(v 2)(v 3)(v 4)(v 5)(v 0)(v 1)(v 6)))
 |Record,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.None_))))))))))))))))))))))))))=>Some(act(before(v 3)(done(v 0)(v 1)(v 2)(rank None)(v 4))))
 |Resume,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))))))))))))=>Some(equation(v 0)(v 1))
 |FromHead,Old(Rk.New Rk.Result)=>Some(act(done(v 2)(v 3)(v 0)(v 1)(v 4)))
 |Finish,Old(Rk.Old(Rw.New Rw.Value))=>Some(act(done(v 1)(v 2)(v 3)(node(rword Rw.Value)[v 0])(v 4)))
 |Finish,Old(Rk.Old(Rw.New Rw.Absent))=>Some(act(done(v 0)(v 1)(v 2)(node(rword Rw.Absent)[])(v 3)))
 |Packed,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.Packed)))))))))))))))))))))))=>Some(equation(v 1)(node(New First)[v 0;v 2;v 3;v 4]))
 |First,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.FieldsCons)))))))))))))))))))))))=>Some(equation(v 1)(node(New Second)[v 0;v 2;v 3;v 4;v 5]))
 |Second,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.FieldsCons)))))))))))))))))))))))=>Some(equation(v 1)(node(New Last)[v 2;v 0;v 3;v 4;v 5;v 6]))
 |Last,Old(Rk.Old(Rw.Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.FieldsNil)))))))))))))))))))))))=>Some(run(v 2)(v 3)(v 4)(v 0)(node(New Left)[v 1;v 5]))
 |Left,New Ranked=>Some(run(v 0)(v 1)(v 2)(v 4)(node(New Right)[v 3;v 5]))
 |Right,New Ranked=>Some(equation(v 4)(node(rword Rw.Combine)[v 3;node(New Finish)[v 0;v 1;v 2;v 5]]))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(Rk.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(Rk.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:Rk.label|-_=>destruct x|x:Rw.label|-_=>destruct x|x:H.label|-_=>destruct x|x:Bank.label|-_=>destruct x|x:V.label|-_=>destruct x|x:D.label|-_=>destruct x|x:Q.label|-_=>destruct x|x:Evt.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:Rk.control|-_=>destruct x|x:Rw.control|-_=>destruct x|x:H.control|-_=>destruct x|x:Bank.control|-_=>destruct x|x:V.control|-_=>destruct x|x:D.control|-_=>destruct x|x:Q.control|-_=>destruct x|x:Evt.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMBranch.control|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:H.kind|-_=>destruct k|x:R.symbol|-_=>destruct x|k:Datatypes.comparison|-_=>destruct k|x:V.template|-_=>destruct x|x:ClosedTarget.op|-_=>destruct x end;try reflexivity;unfold tested;cbn[fresh_rules];match goal with x:R.small|-_=>destruct(Bank.decode x)end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(Rk.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old Rk.pos pos Rk.aux aux Rk.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)Rk.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(Bnd.table x y).
Proof. unfold bnd;rewrite inherited,Rk.bnd_rules;destruct(Bnd.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Definition math s:=Old(Rk.Old s).
Lemma rw_rules x y:table(math x)(math y)=option_map(place math)(Rw.table x y).
Proof. unfold math;rewrite inherited,Rk.inherited;destruct(Rw.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma v_rules x y:table(vlib x)(vlib y)=option_map(place vlib)(V.table x y).
Proof. unfold vlib;rewrite inherited,Rk.inherited,Rw.inherited,H.inherited,Bank.inherited;destruct(V.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,Rk.word,Rw.word,H.word,Bank.word,V.word,D.word,Q.word,Bnd.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma bnd_word {A D0:Set} k(f:A->term label D0):sub_term f(rename bnd(@Bnd.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_lift {A:Set} k:rename bnd(@Bnd.word A k)=word k. Proof. word_proof k. Qed.
Lemma rk_word {A D0:Set} k(f:A->term label D0):sub_term f(rename Old(@Rk.word A k))=word k. Proof. word_proof k. Qed.
Lemma rw_word {A D0:Set} k(f:A->term label D0):sub_term f(rename math(@Rw.word A k))=word k. Proof. word_proof k. Qed.
Lemma v_word {A D0:Set} k(f:A->term label D0):sub_term f(rename vlib(@V.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_val {A D0:Set} x(f:A->term label D0):sub_term f(rename bnd(@Bnd.val A x))=val x.
Proof. unfold val;destruct x as[[[s a]e]|];[change(sub_term f(rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]))=rename bnd(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e]));cbn[rename sub_term map];now rewrite !bnd_word,!bnd_lift|reflexivity]. Qed.
Lemma bnd_store {A D0:Set} t(f:A->term label D0):sub_term f(rename bnd(@Bnd.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Tip)[Bnd.val(Some(s,a,e))]))=node(gate RadixRAMTrie.Tip)[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite bnd_val.
 - change(sub_term f(rename bnd(node(Bnd.gate RadixRAMTrie.Pair)[Bnd.store l;Bnd.store r]))=node(gate RadixRAMTrie.Pair)[rename bnd(Bnd.store l);rename bnd(Bnd.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.
Definition val_view {A:Set} s a e:@val A(Some(s,a,e))=node(gate(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val;change(@rename _ _ bnd A(node(Bnd.gate(RadixRAMTrie.Value s))[Bnd.word a;Bnd.word e])=node(gate(RadixRAMTrie.Value s))[word a;word e]);cbn[rename map];now rewrite !bnd_lift. Qed.
Lemma rk_store {A D0:Set} t(f:A->term label D0):sub_term f(rename Old(@Rk.store A t))=store t.
Proof. unfold Rk.store;rewrite rename_twice;apply bnd_store. Qed.
Lemma v_store {A D0:Set} t(f:A->term label D0):sub_term f(rename vlib(@V.store A t))=store t.
Proof. rewrite <-(@bnd_store A D0 t f);unfold V.store,D.store,Q.store;rewrite !rename_twice;reflexivity. Qed.
Lemma rk_rank {A D0:Set} r(f:A->term label D0):sub_term f(rename Old(@Rk.rank A r))=rank r.
Proof. destruct r;cbn[Rk.rank rank rename sub_term map];now rewrite ?rk_word. Qed.
Lemma rw_rank {A D0:Set} r(f:A->term label D0):sub_term f(rename math(@Rw.rank A r))=rank r.
Proof. destruct r;cbn[Rw.rank rank rename sub_term map];now rewrite ?rw_word. Qed.
Lemma copy {A:Set} p(o:term label A):W.path pos table(equation(word p)(node(row Rows.Copy)[o]))(1+2*length p)(1+2*length p)(equation(node(row Rows.Copied)[word p;word p])o).
Proof. pose proof(@Bnd.copy unit p(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !bnd_word in G. Qed.
Lemma dispose {A:Set} p(z:task A):W.path pos table(act(before(word p)z))(2+length p)(2+length p)(act z).
Proof. destruct z as[x y];pose proof(@Bnd.erase unit p(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Resume)[x;y])Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite bnd_word in G;replace(2+length p)with((1+length p)+1)by lia;eapply W.link;[exact G|apply W.one,W.firing;reflexivity]. Qed.
Lemma record_fire {A:Set} s(x y m src heads p o:term label A):W.path pos table(equation(node(gate(RadixRAMTrie.Value s))[x;y])(node(New Record)[m;src;heads;p;o]))1 1(act(dispatch(Bank.decode s)m src heads p x y o)).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(gate(RadixRAMTrie.Value s))[x;y])[x;y;m;src;heads;p;o])
 (act(dispatch(Bank.decode s)(var 2)(var 3)(var 4)(var 5)(var 0)(var 1)(var 6))))=Some(act(dispatch(Bank.decode s)m src heads p x y o)));destruct(Bank.decode s);reflexivity. Qed.
Lemma access {A:Set} w f db m heads p(o:term label A):Bank.represents w f db->length p=w->Bank.occupied p db->
 exists d n,W.path pos table(run m(store db)heads(word p)o)n n(act(dispatch(V.shape d)m(store db)heads(word p)(word(V.first d))(word(V.second d))o))/\
 V.width w d/\V.read_desc(number p)d=f(number p)/\n<=9*w+12.
Proof. intros M W[[[s a]e]At];destruct(@Bnd.read unit p db(var tt)ltac:(rewrite W;exact(Bank.shape_of M)))as[i[Tr Cost]];rewrite At in Tr,Cost;pose proof(Bank.reads M p W At)as[Width Law].
 pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Reply)[m;heads;word p;o])Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ Tr)as G;
 cbn[Bnd.fetch graft place rename sub_graph sub_term map]in G;rewrite bnd_store,bnd_word,bnd_val,val_view in G;exists(Bank.unpack(s,a,e)),((1+2*length p)+(1+(i+(1+1))));split.
 - eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|apply record_fire].
 - split;[exact Width|split;[exact Law|pose proof(V.width_bounds Width)as H0;change(length a<=w/\length e<=w)in H0;cbn[entry_fee]in Cost;lia]]. Qed.
Lemma read_rank {A:Set} w rs db m src p(o:term label A):Forall(I.uniform w)rs->H.represents w rs 0 db->length p=w->number p<length rs->
 exists r n,W.path pos table(act(inspect false(store db)(word p)(word[])(node(New FromHead)[m;src;o])))n n(act(done m src(store db)(rank r)o))/\
 Rw.space(S w)r/\Rw.numeric r=Rk.raw_rank rs(number p)/\n<=7*w+17.
Proof. intros U M W At;destruct(@Rk.single_rank unit w rs db p(var tt)U M W At)as(r&i&Tr&Widths&Law&Cost).
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New FromHead)[m;src;o])Rk.pos pos Rk.table table(fun _=>eq_refl)inherited _ _ _ _ Tr)as G;
 cbn[Rk.open Rk.found graft place rename sub_graph sub_term map]in G;rewrite !rk_store,!rk_word,rk_rank in G.
 exists r,(i+1);split;[eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|split;[exact Widths|split;[exact Law|lia]]]. Qed.
Lemma applied_rank {A:Set} w rs db m src p a(o:term label A):Forall(I.uniform w)rs->H.represents w rs 0 db->length p=w->number p<length rs->length a=w->number a<length rs->
 exists r n,W.path pos table(act(inspect true(store db)(word p)(word a)(node(New FromHead)[m;src;o])))n n(act(done m src(store db)(rank r)o))/\
 Rw.space(S w)r/\Rw.numeric r=Rk.beta_rank rs(number p)(number a)/\n<=14*w+32.
Proof. intros U M W At Wa Aa;destruct(@Rk.application_rank unit w rs db p a(var tt)U M W At Wa Aa)as(r&i&Tr&Widths&Law&Cost).
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New FromHead)[m;src;o])Rk.pos pos Rk.table table(fun _=>eq_refl)inherited _ _ _ _ Tr)as G;
 cbn[Rk.open Rk.found graft place rename sub_graph sub_term map]in G;rewrite !rk_store,!rk_word,rk_rank in G.
 exists r,(i+1);split;[eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|split;[exact Widths|split;[exact Law|lia]]]. Qed.
Lemma zero {A:Set} p m src heads(o:term label A):W.path pos table(equation(word p)(node(rword(Rw.Extend true))[node(New Finish)[m;src;heads;o]]))((1+2*length p)+1)((1+2*length p)+1)(act(done m src heads(rank(Some(Rw.widen true p)))o)).
Proof. pose proof(@Rw.promote unit true p(var tt))as Tr;pose proof(@W.transferred _ _ _ _ math(fun _:unit=>node(New Finish)[m;src;heads;o])Rw.pos pos Rw.table table(fun _=>eq_refl)rw_rules _ _ _ _ Tr)as G;
 cbn[Rw.expand Rw.returned graft place rename sub_graph sub_term map]in G;rewrite rw_word,rw_rank in G;eapply W.link;[exact G|apply W.one,W.firing;reflexivity]. Qed.
Lemma leaf {A:Set} w rs hdb m src p d(o:term label A):Forall(I.uniform w)rs->H.represents w rs 0 hdb->length p=w->V.width w d->live(length rs)(V.read_desc(number p)d)->V.read_desc(number p)d<>component_rank(number p)->
 exists r n,W.path pos table(act(dispatch(V.shape d)m src(store hdb)(word p)(word(V.first d))(word(V.second d))o))n n(act(done m src(store hdb)(rank r)o))/\
 Rw.space(S w)r/\Rw.numeric r=terminal rs(V.read_desc(number p)d)/\n<=15*w+35.
Proof.
 intros U M P0 Wd Valid NComp;destruct d as[k x y];destruct k;cbn[V.width V.first V.second V.shape V.read_desc addr live]in Wd,Valid,NComp|-*;try contradiction;destruct Wd as[Wx[Wy More]].
 all:cbn in Wx,Wy,More.
 all:try solve[exists None,((2+length p)+((2+length x)+(2+length y)));split;[eapply W.link;[apply dispose|];eapply W.link;[apply dispose|apply dispose]|split;[exact I|split;[reflexivity|lia]]]].
 1:{ exists(Some(Rw.widen true p)),((2+length x)+((2+length y)+((1+2*length p)+1)));split;[eapply W.link;[apply dispose|];eapply W.link;[apply dispose|apply zero]|split;[cbn[Rw.space];now rewrite Rw.wide_length,P0|split;[cbn[Rw.numeric option_map terminal];now rewrite Rw.wide_value|lia]]]. }
 all:try solve[destruct More as[Xe Ye];destruct(@read_rank A w rs hdb m src y o U M Ye Valid)as(r&i&Tr&Wr&Val&Cost);exists r,((2+length p)+((2+length x)+i));split;[eapply W.link;[apply dispose|];eapply W.link;[apply dispose|exact Tr]|split;[exact Wr|split;[exact Val|lia]]]].
 - destruct More as[Xe Ye];destruct Valid as[Xv Yv];destruct(@applied_rank A w rs hdb m src x y o U M Xe Xv Ye Yv)as(r&i&Tr&Wr&Val&Cost);exists r,((2+length p)+i);split;[eapply W.link;[apply dispose|exact Tr]|split;[exact Wr|split;[exact Val|lia]]].
 - destruct(@read_rank A w rs hdb m src x o U M More Valid)as(r&i&Tr&Wr&Val&Cost);exists r,((2+length p)+((2+length y)+i));split;[eapply W.link;[apply dispose|];eapply W.link;[apply dispose|exact Tr]|split;[exact Wr|split;[exact Val|lia]]]. Qed.
Lemma v_lift {A:Set} k:rename vlib(@V.word A k)=word k. Proof. word_proof k. Qed.
Lemma field_cons {A:Set} x xs:@fields A(x::xs)=node(loc L.FieldsCons)[word x;fields xs].
Proof. unfold fields;rewrite V.field_cons;cbn[rename map];now rewrite v_lift. Qed.
Lemma v_fields {A D0:Set} xs(f:A->term label D0):sub_term f(rename vlib(@V.fields A xs))=fields xs.
Proof. induction xs;[reflexivity|];rewrite V.field_cons;cbn[rename sub_term map];now rewrite v_word,IHxs,field_cons. Qed.
Lemma children {A:Set} w rs t p src heads(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->S(number p)<2^w->
 exists l r n,W.path pos table(act(collect(store t)(word p)(node(New Packed)[src;heads;o])))n n(run(store t)src heads(word l)(node(New Left)[word r;o]))/\length l=w/\length r=w/\
 number l=child(map I.decoded rs)(number p)0/\number r=child(map I.decoded rs)(number p)1/\n<=85*w+145.
Proof. intros M U P0 Size;destruct(@V.socket unit w rs t p V.LambdaField(var tt)M U P0 Size)as(ws&i&Path&W&Num&Cost).
 pose proof(@W.transferred _ _ _ _ vlib(fun _:unit=>node(New Packed)[src;heads;o])V.pos pos V.table table(fun _=>eq_refl)v_rules _ _ _ _ Path)as G.
 cbn[V.each graft place rename sub_graph sub_term map]in G;rewrite v_store,v_word,v_fields in G.
 change(W.path pos table(act(collect(store t)(word p)(node(New Packed)[src;heads;o])))i i(equation(node(loc L.Packed)[store t;fields ws])(node(New Packed)[src;heads;o])))in G.
 destruct ws as[|l[|r[|a rest]]];cbn[V.locations V.sites L.offset map]in Num;try discriminate;injection Num as L0 R0;rewrite !field_cons in G.
 exists l,r,(i+(1+(1+(1+1))));split;[eapply W.link;[exact G|];do 3(eapply W.link;[apply W.one,W.firing;reflexivity|]);apply W.one,W.firing;reflexivity|].
 assert(Lw:length l=w)by(rewrite Forall_forall in W;apply W;cbn;auto);assert(Rw0:length r=w)by(rewrite Forall_forall in W;apply W;cbn;auto).
 split;[exact Lw|split;[exact Rw0|split;[exact L0|split;[exact R0|cbn[V.sites length]in Cost;lia]]]]. Qed.
Lemma finish {A:Set} m src heads r(o:term label A):W.path pos table(equation(rank r)(node(New Finish)[m;src;heads;o]))1 1(act(done m src heads(rank r)o)).
Proof. destruct r;apply W.one,W.firing;reflexivity. Qed.
Lemma combine {A:Set} w m src hd l r(o:term label A):Rw.space(S w)l->Rw.space(S w)r->(forall a,l=Some a->S(number a)<2^(S w))->exists result n,
 W.path pos table(act(done m src hd(rank r)(node(New Right)[rank l;o])))n n(act(done m src hd(rank result)o))/\Rw.space(S w)result/\Rw.numeric result=Rw.answer(Rw.numeric l)(Rw.numeric r)/\n<=8*w+25.
Proof. intros L0 R0 Cap;destruct(@Rw.product_rank unit(S w)l r(var tt)L0 R0 Cap)as(z&i&Tr&W&Law&Cost).
 pose proof(@W.transferred _ _ _ _ math(fun _:unit=>node(New Finish)[m;src;hd;o])Rw.pos pos Rw.table table(fun _=>eq_refl)rw_rules _ _ _ _ Tr)as G;
 cbn[Rw.combine Rw.returned graft place rename sub_graph sub_term map]in G;rewrite !rw_rank in G.
 exists z,(1+(i+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|apply finish]|split;[exact W|split;[exact Law|lia]]]. Qed.
Lemma component d p:V.read_desc p d=component_rank p->V.shape d=V.Component.
Proof. destruct d as[[]x y];cbn;congruence. Qed.
Definition small w t r:=forall value,r=Some value->number value<2^w+mass t.
Theorem evaluate {A:Set} w rs t hdb db src sites:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 H.represents w rs 0 hdb->Bank.represents w src db->(forall k,length k=w->Bank.occupied k db<->In(number k)sites)->
 forall expr,proper rs src expr->covered sites expr->mass expr<=length rs->forall p(o:term label A),location(root expr)w p->
 exists r n,W.path pos table(run(store t)(store db)(store hdb)(word p)o)n n(act(done(store t)(store db)(store hdb)(rank r)o))/\
 Rw.space(S w)r/\Rw.numeric r=score rs src expr/\small w expr r/\n<=mass expr*(130*w+240).
Proof.
 intros M U Size Hd Db Keys expr;induction expr as[at_|at_ l IH r JH];intros Good Cov Mass p o [Wp Np];cbn[root]in Np.
 - destruct Good as[P0[Nc Live]];destruct Cov as[In0 _];cbn[root]in P0,In0;destruct(@access A w src db(store t)(store hdb)p o Db Wp ltac:(apply(proj2(Keys p Wp));now rewrite Np))as(d&i&Get&Wd&Text&Cost).
   rewrite Np in Text;destruct(@leaf A w rs hdb(store t)(store db)p d o U Hd Wp Wd ltac:(rewrite Np,Text;exact Live)ltac:(rewrite Np,Text;exact Nc))as(z&n&Trace&W&Law&Co).
   rewrite Np,Text in Law;exists z,(i+n);split;[eapply W.link;[exact Get|exact Trace]|split;[exact W|split;[exact Law|split]]].
   + unfold small;intros v ->;cbn[Rw.numeric option_map]in Law;pose proof(@leaf_bounds w rs d at_ U)as Bound;rewrite Text in Bound;specialize(Bound _ (eq_sym Law));cbn[mass];lia.
   + cbn[mass];lia.
 - destruct Good as[P0[Ty[Lroot[Rroot[Gl Gr]]]]];destruct Cov as[In0[Cl Cr]];cbn[root]in P0,In0;cbn[mass]in Mass.
   destruct(@access A w src db(store t)(store hdb)p o Db Wp ltac:(apply(proj2(Keys p Wp));now rewrite Np))as(d&i&Get&Wd&Text&Cost).
   rewrite Np,Ty in Text;pose proof(@component d at_ Text)as Shape;rewrite Shape in Get;destruct(V.width_bounds Wd)as[Wx Wy].
   destruct(@children A w rs t p(store db)(store hdb)o M U Wp ltac:(lia))as(x&y&j&Child&Xw&Yw&Xn&Yn&Jc);rewrite Np,<-Lroot in Xn;rewrite Np,<-Rroot in Yn.
   destruct(IH Gl Cl ltac:(lia)x(node(New Left)[word y;o])ltac:(split;assumption))as(a&u&Left0&Wa&As&Amp&Uc).
   destruct(JH Gr Cr ltac:(lia)y(node(New Right)[rank a;o])ltac:(split;assumption))as(b&v&Right0&Wb&Bs&Bmp&Vc).
   assert(Bound:forall a0,a=Some a0->S(number a0)<2^(S w))by(intros q Eq0;specialize(Amp q Eq0);rewrite Nat.pow_succ_r' ;lia).
   destruct(@combine A w(store t)(store db)(store hdb)a b o Wa Wb Bound)as(z&f&Last0&Wz&Zs&Fc).
   exists z,(i+((2+length(V.first d))+((2+length(V.second d))+(j+(u+(1+(v+f)))))));split.
   + eapply W.link;[exact Get|];eapply W.link;[apply dispose|];eapply W.link;[apply dispose|];eapply W.link;[exact Child|];eapply W.link;[exact Left0|].
     eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Right0|exact Last0].
   + split;[exact Wz|split;[cbn[score];now rewrite Zs,As,Bs|split]].
     * unfold small;intros c ->;destruct a as[av|],b as[bv|];cbn[Rw.numeric Rw.answer option_map]in Zs;try discriminate;injection Zs as Zs;specialize(Amp av eq_refl);specialize(Bmp bv eq_refl);change(number c=Nat.max(S(number av))(number bv))in Zs;rewrite Zs;cbn[mass];apply Nat.max_lub_lt;lia.
     * cbn[mass];nia. Qed.
Definition controls:=[Save;Reply;Record;Resume;FromHead;Finish;Packed;First;Second;Last;Left;Right;Ranked].
Definition labels:=map Old Rk.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,Rk.finite_signature|right;apply in_map];destruct c;cbn;tauto. Qed.
Print Assumptions evaluate.
Print Assumptions leaf.
Print Assumptions signature.
Print Assumptions finite_signature.
