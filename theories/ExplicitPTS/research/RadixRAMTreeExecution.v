From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileBindings PhysicalHeads RecordContents PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeLoop RadixRAMTreeScalar RadixRAMTreeRuns RadixRAMTreeCosts RadixRAMTreeFacts RadixRAMTreeBorrow RadixRAMDispatch RadixRAMRankAnswer RadixRAMRequests RadixRAMRequestRows RadixRAMRequestFlow RadixRAMSourceBank RadixRAMSource RadixRAMTrie RadixBackendWire RadixOrdinaryJob.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition target_value (xs:list record)(d:RadixRAMDispatch.destination(list bool)):=match d with RadixRAMDispatch.single t=>single(raw_at(number t))|RadixRAMDispatch.product l r=>virtual_product(raw_at(number l))(raw_at(number r))end.
Definition target_ready xs(d:RadixRAMDispatch.destination(list bool))(z:nat):=match d with RadixRAMDispatch.single k=>exists t,placed xs(number k)(CompactRecords.raw_node t)/\z=ClosedTarget.size t
 |RadixRAMDispatch.product k l=>exists t u,placed xs(number k)(CompactRecords.raw_node t)/\placed xs(number l)(CompactRecords.raw_node u)/\z=S(ClosedTarget.size t+ClosedTarget.size u)end.
Definition target_fields w(d:RadixRAMDispatch.destination(list bool)):=match d with RadixRAMDispatch.single k=>RadixRAMRequestRows.sized w k|RadixRAMDispatch.product k l=>RadixRAMRequestRows.sized w k/\RadixRAMRequestRows.sized w l end.
Definition return_ {A:Set} b m id span(o:term RadixRAMTreeLoop.label A):=equation(node(RadixRAMTreeLoop.ord(RadixOrdinaryJob.Answer b))[m;id;span])o.
Section Execution.
Context {A:Set}(run:graph RadixRAMTreeLoop.label A->nat->graph RadixRAMTreeLoop.label A->Prop)
 (local:forall g n z,RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table g n n z->run g n z)
 (link:forall g n u m z,run g n u->run u m z->run g(n+m)z).
Variables(w:nat)(rs:list I.entry)(raw src hd:trie)(ps:list(list bool))(f:library).
Let xs:=map I.decoded rs.
Hypothesis indexed:RadixRAMTreeScalar.banks w rs raw src hd ps f.
Variables(bank orig span:term RadixRAMTreeLoop.label A)(rate:nat).
Let m:=@RadixRAMTreeLoop.store A raw. Let sc:=@RadixRAMTreeLoop.store A src. Let h:=@RadixRAMTreeLoop.store A hd. Let use:=RadixRAMTreeLoop.ordinary bank orig span.
Definition wants p d:=RadixRAMTreeFacts.truth xs f(type_test(number p)inline_field(target_value xs d)).
Definition eq_value p q:=RadixRAMTreeFacts.truth xs f(equality(erased_at(number p))(raw_at(number q))).
Hypothesis source_job:forall p c g d z(o:term RadixRAMTreeLoop.label A),RadixRAMTreeCosts.source_ok xs f(number p)c->RadixRAMSource.width w g->RadixRAMSource.read_desc(number p)g=RecordRequests.source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->
 target_fields w d->target_ready xs d z->exists n,run(RadixRAMTreeLoop.invoke(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))(RadixRAMTreeLoop.wire_target d)bank orig span o)n(return_(wants p d)bank orig span o)/\n<=rate*S z*(w+1).
Hypothesis equality_job:forall p q c t(o:term RadixRAMTreeLoop.label A),RadixRAMTreeCosts.source_ok xs f(number p)c->placed xs(number q)(CompactRecords.raw_node t)->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->
 exists n,run(RadixRAMTreeLoop.invoke RadixOrdinaryJob.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(node(RadixRAMTreeLoop.ord RadixOrdinaryJob.Raw)[RadixRAMTreeLoop.word q])bank orig span o)n(return_(eq_value p q)bank orig span o)/\n<=rate*(w+1).
Definition ranked_bound z c:=(rate+3000)*(1+RadixRAMTreeCosts.rank_weight c+z)*(w+1).
Lemma descriptor_job p c d z(o:term RadixRAMTreeLoop.label A):RadixRAMTreeCosts.source_ok xs f(number p)c->RadixRAMRequestRows.sized w p->target_fields w d->target_ready xs d z->exists n,
 run(RadixRAMTreeLoop.resolve m sc h(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.kind_target d)(RadixRAMTreeRuns.ret use o))n(RadixRAMTreeLoop.out(wants p d)m sc h use o)/\n<=ranked_bound z c.
Proof. intros X P Fields Target;destruct(@RadixRAMTreeBorrow.resolve A w rs raw src hd ps f c p(RadixRAMTreeLoop.kind_target d)(RadixRAMTreeRuns.ret use o)indexed X P)as(g&i&Trace&Width&Law&Cost);
 assert(Wp:length p<=w+1)by(destruct P;lia);fold xs in Law;destruct(RadixRAMDispatch.simple(RadixRAMSource.shape g))eqn:S0;unfold RadixRAMTreeBorrow.quote in Trace;rewrite S0 in Trace.
 - destruct d as[q|l r].
   + destruct Target as[t[Y Z]];destruct(@RadixRAMTreeRuns.inline A w rs raw src hd ps f c p q t g use o indexed X Y P Fields Law S0)as[j[Cmp C]];
     exists(i+(1+j));split;[eapply link;[apply local;exact Trace|];eapply link;[apply local,RadixRAMTreeBorrow.raw_open|apply local;exact Cmp]|unfold ranked_bound;nia].
   + destruct Fields as[[Wl _][Wr _]];destruct(@RadixRAMTreeBorrow.virtual A p l r m sc h use o)as[j[Cmp C]];
     assert(False0:wants p(RadixRAMDispatch.product l r)=false)by(exact(@RadixRAMTreeFacts.virtual_truth xs f(number p)(number l)(number r)g Law S0));exists(i+j);split;[rewrite False0;eapply link;apply local;eassumption|unfold ranked_bound;nia].
 - destruct(@RadixRAMTreeBorrow.release A p (RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))(RadixRAMSource.shape g)d m sc h bank orig span o)as[j[Issue C]];
   destruct(@source_job p c g d z(node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Return)[m;sc;h;o])X Width Law S0 Fields Target)as[k[Guard K]];exists(i+(j+(k+1)));split;
   [eapply link;[apply local;exact Trace|];eapply link;[apply local;exact Issue|];eapply link;[exact Guard|apply local,RadixRAMTreeLoop.restore]|unfold ranked_bound;nia]. Qed.
Definition launch(q:RadixRAMRequests.job(list bool))(o:term RadixRAMTreeLoop.label A):=match q with
 |RadixRAMRequests.sort p=>RadixRAMTreeLoop.sort m sc h(RadixRAMTreeLoop.word p)(RadixRAMTreeRuns.ret use o)
 |RadixRAMRequests.inline p t=>RadixRAMTreeLoop.resolve m sc h(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.raw(RadixRAMTreeLoop.word t))(RadixRAMTreeRuns.ret use o)
 |RadixRAMRequests.virtual p a b=>RadixRAMTreeLoop.resolve m sc h(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.product(RadixRAMTreeLoop.word a)(RadixRAMTreeLoop.word b))(RadixRAMTreeRuns.ret use o)
 |RadixRAMRequests.equal p t=>RadixRAMTreeLoop.act(RadixRAMTreeLoop.send RadixRAMSource.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(RadixRAMTreeLoop.raw(RadixRAMTreeLoop.word t))m sc h use o)
 |RadixRAMRequests.paths p q=>RadixRAMTreeLoop.paths m(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word q)(RadixRAMTreeRuns.pathret sc h use o)
 |RadixRAMRequests.shared _ _ _=>equation(RadixRAMTreeLoop.word[])o end.
Definition meaning j:=RadixRAMRequestFlow.test_job xs(RadixRAMTreeFacts.dtab xs f)(contents_at xs)j.
Lemma scalar j z(o:term RadixRAMTreeLoop.label A):RadixRAMTreeCosts.safe xs f z->RadixRAMRequests.valid_job w j->RadixRAMTreeFacts.issued xs f j z->exists n,run(launch j o)n(RadixRAMTreeLoop.out(meaning j)m sc h use o)/\n<=(rate+3000)*RadixRAMTreeCosts.weight z*(w+1).
Proof. destruct j as[p|p q|p l r|p q|p q|p id t];destruct z as[a c|a c b tree|a c x y v u|a c b t0|x y v u];cbn[RadixRAMTreeFacts.issued RadixRAMRequests.interpret RadixRAMRequests.map_job RadixRAMTreeCosts.demand_of];
 try solve[intros _ _ H;discriminate];try solve[intros _ _ H;destruct(is_pi xs(statement_pos(RadixRAMTreeFacts.dtab xs f)id));discriminate].
 all:intros Good Valid Eq;try solve[cbn[RadixRAMTreeFacts.issued RadixRAMRequests.interpret RadixRAMRequests.map_job RadixRAMTreeCosts.demand_of]in Eq;destruct(is_pi xs(statement_pos(RadixRAMTreeFacts.dtab xs f)(number id)));discriminate].
 all:unfold RadixRAMTreeFacts.issued in Eq;cbn[RadixRAMRequests.interpret RadixRAMRequests.map_job RadixRAMTreeCosts.demand_of]in Eq;try(match type of Eq with context[if ?flag then _ else _]=>destruct flag;discriminate end);inversion Eq;subst;clear Eq.
 all:cbn[RadixRAMTreeCosts.safe]in Good;unfold RadixRAMRequests.valid_job in Valid;cbn[RadixRAMRequests.fields_of]in Valid;repeat match goal with H:Forall _(_::_)|-_=>inversion H;subst;clear H end.
 - destruct(@RadixRAMTreeRuns.sort A w rs raw src hd ps f c p use o indexed Good ltac:(assumption))as[n[Run Cost]];exists n;split;[apply local;exact Run|cbn[RadixRAMTreeCosts.weight];nia].
 - destruct Good as[K Y];destruct(@descriptor_job p c(RadixRAMDispatch.single q)(ClosedTarget.size tree)o K ltac:(assumption)ltac:(assumption)ltac:(now exists tree))as[n[Run Cost]];exists n;split;[exact Run|exact Cost].
 - destruct Good as[K[Y Z]];destruct(@descriptor_job p c(RadixRAMDispatch.product l r)(S(ClosedTarget.size v+ClosedTarget.size u))o K ltac:(assumption)ltac:(split;assumption)ltac:(exists v,u;auto))as[n[Run Cost]];exists n;split;[exact Run|unfold ranked_bound in Cost;cbn[RadixRAMTreeCosts.weight];nia].
 - destruct Good as[K Y];destruct(@equality_job p q c t0(node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Return)[m;sc;h;o])K Y ltac:(assumption)ltac:(assumption))as[n[Run Cost]];exists((1+1)+(n+1));split;[eapply link;[apply local;exact(@RadixRAMTreeLoop.issue A RadixRAMSource.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(RadixRAMDispatch.single q)m sc h bank orig span o)|];eapply link;[exact Run|apply local,RadixRAMTreeLoop.restore]|cbn[RadixRAMTreeCosts.weight];nia].
 - destruct Good as[K Y];destruct(@RadixRAMTreeRuns.paths A w rs raw src hd ps f p q v u use o indexed K Y ltac:(assumption)ltac:(assumption))as[n[Run Cost]];exists n;split;[apply local;exact Run|cbn[RadixRAMTreeCosts.weight];nia]. Qed.
Definition more b rest(o:term RadixRAMTreeLoop.label A):=node(RadixRAMTreeLoop.New(RadixRAMTreeLoop.More b))[RadixRAMTreeLoop.queue rest;o].
Lemma job_word {B:Set} k:rename RadixRAMTreeLoop.job(@RadixRAMRequests.word B k)=RadixRAMTreeLoop.word k. Proof. induction k;[reflexivity|change(node(RadixRAMTreeRuns.trie(RadixRAMTrie.hd(NetWords.Digit a)))[rename RadixRAMTreeLoop.job(@RadixRAMRequests.word B k)]=RadixRAMTreeLoop.word(a::k));now rewrite IHk]. Qed.
Lemma open_one b j js z(o:term RadixRAMTreeLoop.label A):RadixRAMTreeFacts.issued xs f j z->RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table(RadixRAMTreeLoop.loop b(RadixRAMTreeLoop.queue(j::js))m sc h use o)1 1(launch j(more b js o)).
Proof. intro Fit;destruct j as[p|p q|p q r|p q|p q|p id t];[ | | | | |destruct z;unfold RadixRAMTreeFacts.issued in Fit;cbn[RadixRAMRequests.interpret RadixRAMRequests.map_job RadixRAMTreeCosts.demand_of]in Fit;destruct(is_pi xs(statement_pos(RadixRAMTreeFacts.dtab xs f)(number id)));discriminate].
 all:unfold RadixRAMTreeLoop.queue at 1;cbn[RadixRAMRequests.queue RadixRAMRequests.tag RadixRAMRequests.fields_of map List.app rename];rewrite !job_word;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Lemma scalar_cost z:1<=RadixRAMTreeCosts.weight z. Proof. destruct z;cbn[RadixRAMTreeCosts.weight];lia. Qed.
Theorem execute js items:Forall(RadixRAMTreeCosts.safe xs f)items->Forall(RadixRAMRequests.valid_job w)js->Forall2(RadixRAMTreeFacts.issued xs f)js items->forall b(o:term RadixRAMTreeLoop.label A),exists n,
 run(RadixRAMTreeLoop.loop b(RadixRAMTreeLoop.queue js)m sc h use o)n(RadixRAMTreeLoop.final(b&&forallb meaning js)m sc h use o)/\n<=(rate+3002)*RadixRAMTreeCosts.total items*(w+1)+1.
Proof. intros Good Sizes Align;induction Align as[|j z js items Fits Tail IH];intros b o.
 - exists 1;split;[rewrite andb_true_r;apply local,RadixBackendWire.one,RadixBackendWire.firing;reflexivity|cbn[RadixRAMTreeCosts.total fold_right];lia].
 - inversion Good as[|? ? Valid Good'];subst;inversion Sizes as[|? ? Sized Sizes'];subst;destruct(@scalar j z(more b js o)Valid Sized Fits)as[i[Guard Cost]];destruct(IH Good' Sizes'(b&&meaning j)o)as[n[More C]];
   exists(1+(i+(1+n)));split;[eapply link;[apply local;exact(@open_one b j js z o Fits)|];eapply link;[exact Guard|];eapply link;[apply local,RadixBackendWire.one,RadixBackendWire.firing;reflexivity|cbn[forallb];rewrite andb_assoc;exact More]|cbn[RadixRAMTreeCosts.total fold_right];pose proof(scalar_cost z);nia]. Qed.
End Execution.
Print Assumptions execute.
