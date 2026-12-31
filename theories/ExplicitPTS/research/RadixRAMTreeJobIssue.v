From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd ClosedTarget CompactViews CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement FileBindings HeadInputs RecordRequests RecordDecision RecordContents RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeJobMeaning RadixRAMTreeExecution RadixRAMTreeFacts RadixRAMTreeCosts RadixRAMTreeScalar RadixRAMTreeLoop RadixRAMOperandAccess RadixRAMSource RadixRAMDispatch RadixRAMTrie RadixRAMRequestRows RadixOrdinaryJobAccess RadixOrdinaryJobHost RadixOrdinaryFileGuard RadixOrdinaryPiSteps RadixOrdinaryJob RadixArgumentLayout RadixOperandForest RadixOrdinaryLookup.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** Original record addresses are carried as width-indexed bit strings.  A
    point also records the tree denoted by that address in the shared
    ordinary database.  The byte fields in each job are the original
    fields consumed by the port controller. *)
Section File.
Variables(rs:list RadixRAMTrie.I.entry)(f:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn:RadixRAMTrie.trie).
Let xs:=map RadixRAMTrie.I.decoded rs.
Let a:=contents_at xs.
Let X:=RadixOrdinaryJobAccess.point xs f x w.
Let orig:=RadixOrdinaryJobAccess.aliases w x f. Let posns:=RadixOrdinaryJobAccess.positions w x f rows.
Hypotheses (original:xs=emit 0(library_node f)[])(capacity:length rs<2^w)(live:RadixOrdinaryJobAccess.maintains xs w f x m rows ids syn).
Definition issue {U:Set} k u v d(o:term RadixOrdinaryJobHost.label U):=equation(node(RadixOrdinaryJobHost.Ord(RadixOrdinaryJob.Source k))[RadixOrdinaryPiSteps.word u;RadixOrdinaryPiSteps.word v])
 (node(RadixOrdinaryJobHost.Ord RadixOrdinaryJob.Start)[RadixOrdinaryJobAccess.wire_target (fun p:list bool=>p)d;RadixOrdinaryPiSteps.store syn;RadixOrdinaryPiSteps.store orig;RadixOrdinaryPiSteps.store posns;o]).
Definition typed_target(d:RadixRAMDispatch.destination(list bool)):=match d with RadixRAMDispatch.single p=>RadixOrdinaryJob.At p|RadixRAMDispatch.product l r=>RadixOrdinaryJob.Pair l r end.
Definition target_bits(z:RadixOrdinaryJob.target X):=match z with RadixOrdinaryJob.At p=>RadixOrdinaryJob.At(RadixOrdinaryJobAccess.bits p)|RadixOrdinaryJob.Pair p q=>RadixOrdinaryJob.Pair(RadixOrdinaryJobAccess.bits p)(RadixOrdinaryJobAccess.bits q)end.
Lemma raw_point k t:placed xs(number k)(CompactRecords.raw_node t)->RadixRAMRequestRows.sized w k->
 exists y:X,RadixOrdinaryJobAccess.bits y=k /\RadixOrdinaryJobAccess.denotation y=ordinary a(number k).
Proof. intros P Sz;pose proof(@RadixRAMTreeScalar.address w rs k _ capacity Sz P)as[W _];destruct live as[L _];pose proof(@RadixRAMOperandAccess.raw_field xs f x(number k)t original L P)as Site;exists(@RadixOrdinaryJobAccess.Point xs f x w k(ordinary a(number k)) W Site);auto. Qed.
Lemma target_points d n:RadixRAMTreeExecution.target_fields w d->RadixRAMTreeExecution.target_ready xs d n->exists z:RadixOrdinaryJob.target X,target_bits z=typed_target d /\ RadixOrdinaryJobAccess.target_of RadixOrdinaryJobAccess.denotation z=RadixRAMTreeJobMeaning.target a d /\ ClosedTarget.size(RadixRAMTreeJobMeaning.target a d)=n.
Proof. destruct d as[p|p q];intros Sizes At.
 - destruct At as[t[P ->]];destruct(@raw_point p t P Sizes)as[z[Z V]];exists(RadixOrdinaryJob.At z);cbn[target_bits typed_target RadixOrdinaryJobAccess.target_of RadixRAMTreeJobMeaning.target];rewrite Z,V;unfold a;rewrite (proj1(contents_laws xs)_ _ P);auto.
 - destruct Sizes as[Wp Wq];destruct At as[t[u[P[Q ->]]]];destruct(@raw_point p t P Wp)as[z[Z V]],(@raw_point q u Q Wq)as[y[Y U0]];exists(RadixOrdinaryJob.Pair z y);cbn[target_bits typed_target RadixOrdinaryJobAccess.target_of RadixRAMTreeJobMeaning.target];rewrite Z,Y,V,U0;unfold a;rewrite (proj1(contents_laws xs)_ _ P),(proj1(contents_laws xs)_ _ Q);auto. Qed.
Lemma fields_present p c g:RadixRAMTreeCosts.source_ok xs f(number p)c->RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMOperandAccess.view_fields xs f x(RadixRAMSource.read_desc(number p)g).
Proof. intros(env&L&P&Scope&Slots&Heads&_) ->;destruct live as[Logic[_[Legal _]]];eapply(@RadixRAMOperandAccess.source_fields xs f x(RadixRAMTreeFacts.dtab xs f)0 blank_bank c(number p)env L);try assumption;[intros i N;lia|reflexivity]. Qed.
Lemma points p g:RadixRAMOperandAccess.view_fields xs f x(RadixRAMSource.read_desc(number p)g)->RadixRAMSource.width w g->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->
 exists j:RadixOrdinaryJobAccess.operand_source X,RadixOrdinaryJobAccess.sized w j /\RadixOrdinaryJobAccess.arg_kind j=RadixRAMTreeLoop.kind(RadixRAMSource.shape g) /\RadixOrdinaryJobAccess.fields RadixOrdinaryJobAccess.bits j=(RadixRAMSource.first g,RadixRAMSource.second g) /\RadixOrdinaryJobAccess.meaning_of RadixOrdinaryJobAccess.denotation j=RadixRAMTreeJobMeaning.result a g.
Proof. intros P Wide Comp;destruct g as[k l r];destruct k;cbn[RadixRAMSource.shape RadixRAMDispatch.simple]in Comp;try discriminate;cbn[RadixRAMSource.read_desc RadixRAMSource.shape RadixRAMSource.first RadixRAMSource.second RadixRAMOperandAccess.view_fields RadixRAMOperandAccess.base]in P;
 cbn[RadixRAMSource.width RadixRAMSource.shape RadixRAMSource.first RadixRAMSource.second]in Wide;destruct Wide as[Wl[Wr Eq]].
 - exists(RadixOrdinaryJobAccess.Displace true l(@RadixOrdinaryJobAccess.Point xs f x w r(erased a(number r))(proj2 Eq)P));cbn[RadixOrdinaryJobAccess.sized];repeat first[reflexivity|split|exact(proj1 Eq)|tauto].
 - exists(RadixOrdinaryJobAccess.Displace false l(@RadixOrdinaryJobAccess.Point xs f x w r(ordinary a(number r))(proj2 Eq)P));cbn[RadixOrdinaryJobAccess.sized];repeat first[reflexivity|split|exact(proj1 Eq)|tauto].
 - exists(RadixOrdinaryJobAccess.Compose(@RadixOrdinaryJobAccess.Point xs f x w l(erased a(number l))(proj1 Eq)(proj1 P))(@RadixOrdinaryJobAccess.Point xs f x w r(ordinary a(number r))(proj2 Eq)(proj2 P)));repeat first[reflexivity|split|exact I].
 - exists(RadixOrdinaryJobAccess.Apply(@RadixOrdinaryJobAccess.Point xs f x w l(ordinary a(number l))(proj1 Eq)(proj1 P))(@RadixOrdinaryJobAccess.Point xs f x w r(erased a(number r))(proj2 Eq)(proj2 P)));repeat first[reflexivity|split|exact I].
 - exists(RadixOrdinaryJobAccess.Erase(@RadixOrdinaryJobAccess.Point xs f x w l(erased a(number l))Eq P)r);repeat first[reflexivity|split|assumption]. Qed.
Lemma target_wire {U:Set}(d:RadixOrdinaryJob.target X):@RadixOrdinaryJobAccess.wire_target U X RadixOrdinaryJobAccess.bits d=RadixOrdinaryJobAccess.wire_target(fun k:list bool=>k)(target_bits d). Proof. destruct d;reflexivity. Qed.
Theorem source {U:Set} p c g d n(o:term RadixOrdinaryJobHost.label U):RadixRAMTreeCosts.source_ok xs f(number p)c->RadixRAMSource.width w g->RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->RadixRAMTreeExecution.target_fields w d->RadixRAMTreeExecution.target_ready xs d n->exists v,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(issue(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMSource.first g)(RadixRAMSource.second g)(typed_target d)o)v v(RadixOrdinaryFileGuard.done_(RadixRAMTreeExecution.wants rs f p d)syn orig posns o) /\v<=(100*100)*S n*(w+1).
Proof. intros Ok Wide Law Non Fields Ready;destruct(@points p g (@fields_present p c g Ok Law) Wide Non)as(j&Sz&Kind&Bits&Meaning);destruct(@target_points d n Fields Ready)as[z[Z[V Mass]]].
 destruct(@RadixOrdinaryJobAccess.raw_job xs f x w m rows ids syn live U j z o Sz)as[b[i[Go[Yes Cost]]]];
 assert(B:b=RadixRAMTreeExecution.wants rs f p d)by(apply eq_true_iff_eq;rewrite Yes,Meaning,V;apply iff_sym,RadixRAMTreeJobMeaning.source_guard;assumption).
 assert(Target:RadixOrdinaryJobAccess.wire_target (U:=U) RadixOrdinaryJobAccess.bits z=RadixOrdinaryJobAccess.wire_target(fun k:list bool=>k)(typed_target d))by(rewrite target_wire,Z;reflexivity).
 assert(Start:RadixOrdinaryJobAccess.invoke RadixOrdinaryJobAccess.bits j z syn orig posns o=issue(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMSource.first g)(RadixRAMSource.second g)(typed_target d)o)by(unfold RadixOrdinaryJobAccess.invoke,issue;rewrite Bits;cbv beta iota zeta;repeat first[reflexivity|exact Kind|exact Target|progress f_equal]).
 exists i;split;[fold orig posns in Go;now rewrite Start,B in Go|unfold RadixOrdinaryJobAccess.rate in Cost;rewrite V,Mass in Cost;destruct(RadixOrdinaryJobAccess.is_quick RadixOrdinaryJobAccess.denotation j z);nia]. Qed.
Theorem equality {U:Set} p q c t(o:term RadixOrdinaryJobHost.label U):RadixRAMTreeCosts.source_ok xs f(number p)c->placed xs(number q)(CompactRecords.raw_node t)->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->
 exists n,RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(issue RadixOrdinaryJob.Erased p[](RadixOrdinaryJob.At q)o)n n(RadixOrdinaryFileGuard.done_(RadixRAMTreeExecution.eq_value rs f p q)syn orig posns o) /\n<=(12*100)*(w+1).
Proof. intros Ok P Sp Sq;pose proof(@RadixRAMTreeScalar.source_location w rs p c f Ok capacity Sp)as[Wp _];destruct Ok as(env&L&Y&Sco&_);pose proof live as[Logic[_[Legal _]]];
 set(z:=@RadixOrdinaryJobAccess.Point xs f x w p(erased a(number p))Wp(@RadixRAMOperandAccess.erased_field xs f x(number p)c 0(length env)original Legal Y Sco));destruct(@raw_point q t P Sq)as[u[Uq Value]];
 destruct(@RadixOrdinaryJobAccess.raw_job xs f x w m rows ids syn live U (RadixOrdinaryJobAccess.Erase z[]) (RadixOrdinaryJob.At u)o ltac:(cbn[RadixOrdinaryJobAccess.sized length];lia))as[b[i[Go[Yes Cost]]]];
 assert(B:b=RadixRAMTreeExecution.eq_value rs f p q)by(apply eq_true_iff_eq;rewrite Yes,RadixRAMTreeJobMeaning.literal_guard;cbn[RadixOrdinaryJobAccess.meaning_of RadixOrdinaryJobAccess.target_of];rewrite Value;reflexivity).
 exists i;split;[unfold RadixOrdinaryJobAccess.invoke in Go;cbn[RadixOrdinaryJobAccess.fields RadixOrdinaryJobAccess.arg_kind RadixOrdinaryJobAccess.wire_target]in Go;rewrite Uq,B in Go;exact Go|exact Cost]. Qed.
End File.
Print Assumptions source.
Print Assumptions equality.
