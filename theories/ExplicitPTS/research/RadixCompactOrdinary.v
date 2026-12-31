From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd ClosedTarget CompactViews CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement FileBindings HeadInputs RecordRequests RecordDecision RecordContents RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixCompactJobRate RadixRAMCompactItems RadixRAMTreeJobIssue RadixRAMTreeJobMeaning RadixRAMTreeExecution RadixRAMTreeFacts RadixRAMTreeCosts RadixRAMTreeScalar RadixRAMTreeLoop RadixRAMOperandAccess RadixRAMSource RadixRAMDispatch RadixRAMTrie RadixRAMRequestRows RadixOrdinaryJobAccess RadixOrdinaryJobHost RadixOrdinaryFileGuard RadixOrdinaryPiSteps RadixOrdinaryJob RadixArgumentLayout RadixOperandForest RadixOrdinaryLookup.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section File.
Variables(rs:list RadixRAMTrie.I.entry)(f:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn:RadixRAMTrie.trie).
Let xs:=map RadixRAMTrie.I.decoded rs.
Let a:=contents_at xs.
Let X:=RadixOrdinaryJobAccess.point xs f x w.
Let orig:=RadixOrdinaryJobAccess.aliases w x f. Let posns:=RadixOrdinaryJobAccess.positions w x f rows.
Hypotheses (original:xs=emit 0(library_node f)[])(capacity:length rs<2^w)(live:RadixOrdinaryJobAccess.maintains xs w f x m rows ids syn).
Lemma global_fields p c g:RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMOperandAccess.view_fields xs f x(RadixRAMSource.read_desc(number p)g).
Proof. intros(k&G&env&L&Lim&Global&P&Scope&Slots&Heads&_) ->;destruct live as[Logic[_[Legal _]]];eapply(@RadixRAMOperandAccess.source_fields xs f x(RadixRAMTreeFacts.dtab xs f)k G c(number p)env L);try assumption;reflexivity. Qed.
Theorem source {U:Set} p c g d n(o:term RadixOrdinaryJobHost.label U):RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMSource.width w g->RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->RadixRAMTreeExecution.target_fields w d->RadixRAMTreeExecution.target_ready xs d n->exists v,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(RadixRAMTreeJobIssue.issue f x w rows syn(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMSource.first g)(RadixRAMSource.second g)(RadixRAMTreeJobIssue.typed_target d)o)v v(RadixOrdinaryFileGuard.done_(RadixRAMTreeExecution.wants rs f p d)syn orig posns o) /\v<=(100*100)*S n*(w+1) /\
 (forall t,d=RadixRAMDispatch.single t->RadixRAMSource.shape g<>RadixRAMSource.Applied->closed 0(ordinary a(number t))->v<=(12*100)*(w+1)).
Proof. intros Ok Wide Law Non Fields Ready;destruct(@RadixRAMTreeJobIssue.points rs f x w p g (@global_fields p c g Ok Law) Wide Non)as(j&Sz&Kind&Bits&Meaning);destruct(@RadixRAMTreeJobIssue.target_points rs f x w m rows ids syn original capacity live d n Fields Ready)as[z[Z[V Mass]]].
 destruct(@RadixOrdinaryJobAccess.raw_job xs f x w m rows ids syn live U j z o Sz)as[b[i[Go[Yes Cost]]]];
 assert(B:b=RadixRAMTreeExecution.wants rs f p d)by(apply eq_true_iff_eq;rewrite Yes,(@RadixRAMTreeJobMeaning.source_guard rs f p d g Law Non);split;intro E;[etransitivity;[symmetry;exact Meaning|etransitivity;[exact E|exact V]]|etransitivity;[exact Meaning|etransitivity;[exact E|symmetry;exact V]]]).
 assert(Target:RadixOrdinaryJobAccess.wire_target (U:=U) RadixOrdinaryJobAccess.bits z=RadixOrdinaryJobAccess.wire_target(fun k:list bool=>k)(RadixRAMTreeJobIssue.typed_target d))by(rewrite RadixRAMTreeJobIssue.target_wire,Z;reflexivity).
 assert(Start:RadixOrdinaryJobAccess.invoke RadixOrdinaryJobAccess.bits j z syn orig posns o=RadixRAMTreeJobIssue.issue f x w rows syn(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMSource.first g)(RadixRAMSource.second g)(RadixRAMTreeJobIssue.typed_target d)o)by(unfold RadixOrdinaryJobAccess.invoke,RadixRAMTreeJobIssue.issue;rewrite Bits;cbv beta iota zeta;repeat first[reflexivity|exact Kind|exact Target|progress f_equal]).
 exists i;split;[rewrite <-Start,<-B;exact Go|split].
 - eapply Nat.le_trans;[exact Cost|];pose proof(@RadixCompactJobRate.raw_cost X w RadixOrdinaryJobAccess.denotation j z)as C;replace n with (ClosedTarget.size (RadixOrdinaryJobAccess.target_of RadixOrdinaryJobAccess.denotation z));[exact C|rewrite V;exact Mass].
 - intros t -> N Cl;destruct z as[q|q u];try discriminate;cbn [RadixOrdinaryJobAccess.target_of RadixRAMTreeJobMeaning.target]in V;
   assert(NonJob:RadixOrdinaryJobAccess.arg_kind j<>RadixOrdinaryJob.Applied)by(rewrite Kind;destruct(RadixRAMSource.shape g);cbn[RadixRAMTreeLoop.kind];congruence).
   assert(Cq:closed 0 (RadixOrdinaryJobAccess.denotation q))by(rewrite V;exact Cl).
   pose proof(@RadixCompactJobRate.shared_cost X w RadixOrdinaryJobAccess.denotation j q NonJob Cq)as K;rewrite <-K;exact Cost. Qed.
Theorem equality {U:Set} p q c t(o:term RadixOrdinaryJobHost.label U):RadixRAMCompactItems.source_ok xs f(number p)c->placed xs(number q)(CompactRecords.raw_node t)->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->
 exists n,RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(RadixRAMTreeJobIssue.issue f x w rows syn RadixOrdinaryJob.Erased p[](RadixOrdinaryJob.At q)o)n n(RadixOrdinaryFileGuard.done_(RadixRAMTreeExecution.eq_value rs f p q)syn orig posns o) /\n<=(12*100)*(w+1).
Proof. intros Ok P Sp Sq;destruct Ok as(k&G&env&L&Lim&Global&Y&Sco&_);pose proof(@RadixRAMTreeScalar.address w rs p _ capacity Sp Y)as[Wp _];pose proof live as[Logic[_[Legal _]]];
 set(z:=@RadixOrdinaryJobAccess.Point xs f x w p(erased a(number p))Wp(@RadixRAMOperandAccess.erased_field xs f x(number p)c k(length env)original Legal Y Sco));destruct(@RadixRAMTreeJobIssue.raw_point rs f x w m rows ids syn original capacity live q t P Sq)as[u[Uq Value]];
 destruct(@RadixOrdinaryJobAccess.raw_job xs f x w m rows ids syn live U (RadixOrdinaryJobAccess.Erase z[]) (RadixOrdinaryJob.At u)o ltac:(cbn[RadixOrdinaryJobAccess.sized length];lia))as[b[i[Go[Yes Cost]]]];
 assert(B:b=RadixRAMTreeExecution.eq_value rs f p q)by(apply eq_true_iff_eq;rewrite Yes,RadixRAMTreeJobMeaning.literal_guard;cbn[RadixOrdinaryJobAccess.meaning_of RadixOrdinaryJobAccess.target_of];split;intro E;[etransitivity;[exact E|exact Value]|etransitivity;[exact E|symmetry;exact Value]]).
 exists i;split;[unfold RadixOrdinaryJobAccess.invoke in Go;cbn[RadixOrdinaryJobAccess.fields RadixOrdinaryJobAccess.arg_kind RadixOrdinaryJobAccess.wire_target]in Go;rewrite <-B,<-Uq;exact Go|exact Cost]. Qed.
End File.
Print Assumptions source.
Print Assumptions equality.
