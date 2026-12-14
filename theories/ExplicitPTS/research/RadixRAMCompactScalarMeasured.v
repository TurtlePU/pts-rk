From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileBindings PhysicalHeads RecordContents PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMCompactScalarRun RadixRAMCompactScalar RadixRAMTreeExecution RadixRAMTreeLoop RadixRAMTreeScalar RadixRAMTreeRuns RadixRAMTreeCosts RadixRAMTreeFacts RadixRAMTreeBorrow RadixRAMDispatch RadixRAMRankAnswer RadixRAMRequests RadixRAMRequestRows RadixRAMRequestFlow RadixRAMSourceBank RadixRAMSource RadixRAMTrie RadixBackendWire RadixOrdinaryJob.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Import RadixRAMTreeExecution.
Section Execution.
Context {A:Set}(run:graph RadixRAMTreeLoop.label A->nat->graph RadixRAMTreeLoop.label A->Prop)
 (local:forall g n z,RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table g n n z->run g n z)
 (link:forall g n u m z,run g n u->run u m z->run g(n+m)z).
Variables(w:nat)(rs:list I.entry)(raw src hd:trie)(ps:list(list bool))(f:library).
Let xs:=map I.decoded rs.
Hypothesis indexed:RadixRAMTreeScalar.banks w rs raw src hd ps f.
Variables(bank orig span:term RadixRAMTreeLoop.label A)(rate:nat).
Let m:=@RadixRAMTreeLoop.store A raw. Let sc:=@RadixRAMTreeLoop.store A src. Let h:=@RadixRAMTreeLoop.store A hd. Let use:=RadixRAMTreeLoop.ordinary bank orig span.
Local Abbreviation wants:=(@RadixRAMTreeExecution.wants rs f).
Local Abbreviation eq_value:=(@RadixRAMTreeExecution.eq_value rs f).
Hypothesis source_job:forall p c g d z(o:term RadixRAMTreeLoop.label A),RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMSource.width w g->RadixRAMSource.read_desc(number p)g=RecordRequests.source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->
 target_fields w d->target_ready xs d z->exists n,run(RadixRAMTreeLoop.invoke(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))(RadixRAMTreeLoop.wire_target d)bank orig span o)n(return_(wants p d)bank orig span o)/\n<=rate*S z*(w+1).
Hypothesis equality_job:forall p q c t(o:term RadixRAMTreeLoop.label A),RadixRAMCompactItems.source_ok xs f(number p)c->placed xs(number q)(CompactRecords.raw_node t)->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->
 exists n,run(RadixRAMTreeLoop.invoke RadixOrdinaryJob.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(node(RadixRAMTreeLoop.ord RadixOrdinaryJob.Raw)[RadixRAMTreeLoop.word q])bank orig span o)n(return_(eq_value p q)bank orig span o)/\n<=rate*(w+1).
Local Abbreviation ranked_bound:=(@RadixRAMTreeExecution.ranked_bound w rate).
Lemma descriptor_job p c d z(o:term RadixRAMTreeLoop.label A):RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMRequestRows.sized w p->target_fields w d->target_ready xs d z->exists n,
 run(RadixRAMTreeLoop.resolve m sc h(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.kind_target d)(RadixRAMTreeRuns.ret use o))n(RadixRAMTreeLoop.out(wants p d)m sc h use o)/\n<=ranked_bound z c.
Proof. intros X P Fields Target;destruct(@RadixRAMCompactScalarRun.resolve_loop A w rs raw src hd ps f c p(RadixRAMTreeLoop.kind_target d)(RadixRAMTreeRuns.ret use o)indexed X P)as(g&i&Trace&Width&Law&Cost);
 assert(Wp:length p<=w+1)by(destruct P;lia);fold xs in Law;destruct(RadixRAMDispatch.simple(RadixRAMSource.shape g))eqn:S0;unfold RadixRAMTreeBorrow.quote in Trace;rewrite S0 in Trace.
 - destruct d as[q|l r].
   + destruct Target as[t[Y Z]];destruct(@RadixRAMCompactScalarRun.inline_loop A w rs raw src hd ps f c p q t g use o indexed X Y P Fields Law S0)as[j[Cmp C]];
     exists(i+(1+j));split;[eapply link;[apply local;exact Trace|];eapply link;[apply local,RadixRAMTreeBorrow.raw_open|apply local;exact Cmp]|unfold RadixRAMTreeExecution.ranked_bound;nia].
   + destruct Fields as[[Wl _][Wr _]];destruct(@RadixRAMTreeBorrow.virtual A p l r m sc h use o)as[j[Cmp C]];
     assert(False0:wants p(RadixRAMDispatch.product l r)=false)by(exact(@RadixRAMTreeFacts.virtual_truth xs f(number p)(number l)(number r)g Law S0));exists(i+j);split;[eapply link;[apply local;exact Trace|apply local;exact(eq_rect_r(fun v=>RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table (RadixRAMTreeBorrow.rank m sc h(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.product(RadixRAMTreeLoop.word l)(RadixRAMTreeLoop.word r))(RadixRAMTreeRuns.ret use o))j j(RadixRAMTreeLoop.out v m sc h use o))Cmp False0)]|unfold RadixRAMTreeExecution.ranked_bound;nia].
 - destruct(@RadixRAMTreeBorrow.release A p (RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))(RadixRAMSource.shape g)d m sc h bank orig span o)as[j[Issue C]];
   destruct(@source_job p c g d z(node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Return)[m;sc;h;o])X Width Law S0 Fields Target)as[k[Guard K]];exists(i+(j+(k+1)));split;
   [eapply link;[apply local;exact Trace|];eapply link;[apply local;exact Issue|];eapply link;[exact Guard|apply local,RadixRAMTreeLoop.restore]|unfold RadixRAMTreeExecution.ranked_bound;nia]. Qed.
Lemma scalar j z(o:term RadixRAMTreeLoop.label A):RadixRAMCompactItems.safe xs f(RadixRAMCompactItems.ordinary z)->RadixRAMRequests.valid_job w j->RadixRAMRequests.map_job number j=RadixRAMCompactItems.job(RadixRAMCompactItems.ordinary z)->exists n,run(@RadixRAMTreeExecution.launch A raw src hd bank orig span j o)n(RadixRAMTreeLoop.out(@RadixRAMTreeExecution.meaning rs f j)m sc h use o)/\n<=(rate+3000)*RadixRAMTreeCosts.weight z*(w+1).
Proof. destruct j as[p|p q|p l r|p q|p q|owner id arg];destruct z as[a c|a c b tree|a c x y v u|a c b t0|x y v u];intros Good Valid Eq;cbn[RadixRAMRequests.map_job RadixRAMCompactItems.job]in Eq;try discriminate;inversion Eq;subst;clear Eq.
 all:cbn[RadixRAMCompactItems.safe]in Good;unfold RadixRAMRequests.valid_job in Valid;cbn[RadixRAMRequests.fields_of]in Valid;repeat match goal with H:Forall _(_::_)|-_=>inversion H;subst;clear H end.
 - destruct(@RadixRAMCompactScalarRun.sort_loop A w rs raw src hd ps f c p use o indexed Good ltac:(assumption))as[n[Run Cost]];exists n;split;[apply local;exact Run|cbn[RadixRAMTreeCosts.weight];nia].
 - destruct Good as[K Y];destruct(@descriptor_job p c(RadixRAMDispatch.single q)(ClosedTarget.size tree)o K ltac:(assumption)ltac:(assumption)ltac:(now exists tree))as[n[Run Cost]];exists n;split;[exact Run|exact Cost].
 - destruct Good as[K[Y Z]];destruct(@descriptor_job p c(RadixRAMDispatch.product l r)(S(ClosedTarget.size v+ClosedTarget.size u))o K ltac:(assumption)ltac:(split;assumption)ltac:(exists v,u;auto))as[n[Run Cost]];exists n;split;[exact Run|unfold RadixRAMTreeExecution.ranked_bound in Cost;cbn[RadixRAMTreeCosts.weight];nia].
 - destruct Good as[K Y];destruct(@equality_job p q c t0(node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Return)[m;sc;h;o])K Y ltac:(assumption)ltac:(assumption))as[n[Run Cost]];exists((1+1)+(n+1));split;[eapply link;[apply local;exact(@RadixRAMTreeLoop.issue A RadixRAMSource.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(RadixRAMDispatch.single q)m sc h bank orig span o)|];eapply link;[exact Run|apply local,RadixRAMTreeLoop.restore]|cbn[RadixRAMTreeCosts.weight];nia].
 - destruct Good as[K Y];destruct(@RadixRAMTreeRuns.paths A w rs raw src hd ps f p q v u use o indexed K Y ltac:(assumption)ltac:(assumption))as[n[Run Cost]];exists n;split;[apply local;exact Run|cbn[RadixRAMTreeCosts.weight];nia]. Qed.
End Execution.
Print Assumptions descriptor_job.
Print Assumptions scalar.
