From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixAtlasPorts RadixAtlasEncoding.
From PTSrk.ExplicitPTS.research Require RadixForestCatalog RadixSliceFlow RadixCatalogGeometry RadixJointBounds RadixForestRun RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition sourcec {A:Set} s(xs:list(term label A)):=node(Old(RadixSliceHost.Rows(RadixSliceRows.C s)))xs.
Definition staged {A:Set} f rr os(hold:term RadixSliceHost.label A)(tokens marker a limit a0 saved_:term label A):=
 let pin:=RadixCatalog.operands_size os in let pad:=pin+1 in let es:=RadixCatalog.located 0 os in
 equation(sourcec RadixSliceRows.Finished[tokens;sourcec RadixSliceRows.Open[local(digits f pin);local(digits f pad);marker];
 draw hold(RadixSliceRun.owners f(map(rawowner f rr)(rev es)));a;limit])(node(Old(RadixSliceHost.C RadixSliceHost.Keep))[a0;saved_]).
Definition park {A:Set}(words marker a limit a0 saved_:term label A):=c Park[words;marker;a;limit;a0;saved_].
Definition returned {A:Set} f rr os(o:term label A):=let pin:=RadixCatalog.operands_size os in let bank:=RadixCatalog.catalog_bank os in let cap:=RadixCapacity.cap pin in
 graft inst(fun _:unit=>o)(equation(RadixForestPorts.c RadixForestPorts.Done[RadixForestRun.atlas f(RadixCatalog.padded_atlas os);
 RadixForestCatalog.dirs f rr pin(RadixCatalog.located 0 os)(RadixForestPorts.c RadixForestPorts.Empty[]);
 RadixForestRun.field f pin;RadixForestRun.field f(length bank);RadixForestRun.field f 0;RadixForestRun.field f cap])(var tt)).
Lemma operand_count os:forall p,length(RadixCatalog.located p os)<=RadixCatalog.operands_size os.
Proof. induction os;intro p;[reflexivity|cbn[RadixCatalog.located length];specialize(IHos(p+ClosedTarget.size a));
 change(S(length(RadixCatalog.located(p+ClosedTarget.size a)os))<=ClosedTarget.size a+RadixCatalog.operands_size os);pose proof(RadixSliceForest.positive a);lia]. Qed.
Lemma bank_size os:length(RadixCatalog.catalog_bank os)=RadixCatalog.operands_size os+1.
Proof. unfold RadixCatalog.catalog_bank,RadixCatalog.catalog_text;rewrite length_map,length_app,RadixCatalog.flat_prefix_length;reflexivity. Qed.
Theorem atlas {A:Set} f m rr os(hold:term RadixSliceHost.label A)(tokens marker a limit a0 saved_:term label A):
 let pin:=RadixCatalog.operands_size os in let es:=RadixCatalog.located 0 os in let cap:=RadixCapacity.cap pin in
 RadixInternKeys.valid f m rr->cap<2^f->Forall(RadixForestCatalog.admissible f rr cap)es->
 exists d,RadixBackendWire.path pos table(staged f rr os hold tokens marker a limit a0 saved_)d d(returned f rr os(park tokens marker a limit a0 saved_)) /\
 d<=(65*f+146)*pin+8*f+20.
Proof. intros pin es cap Good Cap All;set(pad:=pin+1);set(keep:=park tokens marker a limit a0 saved_).
 set(next:=c Go[field f pin;field f pad;field f 0;field f cap;keep]).
 set(pool:=draw hold(RadixSliceRun.owners f(map(rawowner f rr)(rev es)))).
 set(k3:=c LengthWord[field f pin;field f cap;marker;tokens;pool;a;limit;a0;saved_]).
 set(k2:=c CapWord[field f pin;local(digits f pad);marker;tokens;pool;a;limit;a0;saved_]).
 set(k1:=c FirstWord[local(digits f cap);local(digits f pad);marker;tokens;pool;a;limit;a0;saved_]).
 set(k0:=c CapSet[local(digits f pad);marker;tokens;pool;a;limit;a0;saved_]).
 assert(Pin:pin<2^f)by(pose proof(RadixCatalogGeometry.cap_covers pin)as U;fold cap in U;lia).
 pose proof(@capacity A f pin k0 Pin Cap)as P0.
 pose proof(@convert A(digits f pin)false k1)as P1;pose proof(@convert A(digits f cap)false k2)as P2;pose proof(@convert A(digits f pad)true k3)as P3.
 rewrite digits_length in P1,P2,P3;unfold converted in P3;rewrite digits_length,RadixOperandClasses.zeros in P3.
 destruct(@pack A hold f rr(rev es)next keep)as[d[P4 D4]].
 destruct(@RadixForestCatalog.whole unit f m rr os(var tt)Good Cap All)as[v[P5 D5]].
 pose proof(@transfer _ unit A inst(fun _=>keep)RadixForestPorts.pos RadixForestPorts.table polarity fold_hit _ _ _ _ P5)as Go.
 lazymatch type of Go with RadixBackendWire.path _ _ _ _ _ ?finish=>change(RadixBackendWire.path pos table
 (equation(put keep(RadixForestCatalog.owners f rr(rev es)))(fc RadixForestPorts.Walk[
 put keep(rename RadixForestPorts.Bundle(RadixBundleRun.word(digits f pin)));put keep(rename RadixForestPorts.Bundle(RadixBundleRun.word(digits f(length(RadixCatalog.catalog_bank os)))));
 put keep(rename RadixForestPorts.Bundle(RadixBundleRun.word(digits f 0)));put keep(rename RadixForestPorts.Bundle(RadixBundleRun.word(digits f cap)));
 sort RadixPorts.EndKey[];fc RadixForestPorts.Empty[];keep]))v v finish)in Go end.
 rewrite !sort_word,bank_size in Go;fold pin pad in Go. eexists;split.
 - unfold returned;rewrite bank_size;fold pin pad cap;step1;step1;eapply RadixBackendWire.link;[exact P0|];step1;eapply RadixBackendWire.link;[exact P1|];step1;eapply RadixBackendWire.link;[exact P2|];step1;
   eapply RadixBackendWire.link;[exact P3|];step1;eapply RadixBackendWire.link;[exact P4|];step1;exact Go.
 - rewrite length_rev in D4;pose proof(@operand_count os 0)as L;fold es pin in L;fold pin in D5;nia. Qed.
Definition retained {A:Set} w lib mode m rs rr(h bank o:term RadixJointNameHost.J.label A):=
 let f:=S(S w) in let hold:=RadixSliceFlow.keep0 w lib mode m rs rr h bank o in let os:=RadixOperands.file_operands lib in
 let a:=RadixArgumentLayout.total(RadixJointInput.args lib) in let pin:=RadixCatalog.operands_size os in
 park(draw hold(RadixSliceRun.words(RadixSliceForest.operand_words f os)))
 (draw hold(RadixSliceRun.rows f(RadixSliceRun.occurrences(RadixSliceForest.owned(RadixClassGroups.name f rs)AdaptiveMarker.marker pin))))
 (draw hold(RadixSliceRun.field f a))(draw hold(RadixSliceRun.field f(a+pin+1)))
 (rename Old(RadixSliceFlow.word RadixPositionPorts.Dir(digits w a)))(rename Old(RadixSliceFlow.packed w lib mode m rs rr h bank o)).
Definition output {A:Set} w lib mode m rs rr(h bank o:term RadixJointNameHost.J.label A):=
 returned(S(S w))rs(RadixOperands.file_operands lib)(retained w lib mode m rs rr h bank o).
Theorem materialize {A:Set} w src mode(pt:term RadixBackendSyntax.label A) lib m rs rr ids(h bank o:term RadixJointNameHost.J.label A):
 let f:=S(S w)in let ts:=RadixJointBounds.forest lib in RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->
 RadixBackendSyntax.width_ok src pt->scoped_file lib=true->src<w->2<=w->2*RadixArgumentLayout.lib_size lib<=2^w->
 RadixInternKeys.valid f m rs->Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 exists d,RadixBackendWire.path pos table(place Old(RadixSliceFlow.output w lib mode m rs rr h bank o))d d(output w lib mode m rs rr h bank o) /\
 d<=(65*f+146)*RadixCatalog.operands_size(RadixOperands.file_operands lib)+8*f+20.
Proof. intros f ts Rep Wd Sc Sw Two Space Good Names;destruct(@RadixCatalogGeometry.file A w src pt lib m rs ids Rep Wd Sc Sw Two Space Good Names)as[Cap All].
 set(hold:=RadixSliceFlow.keep0 w lib mode m rs rr h bank o);set(os:=RadixOperands.file_operands lib);set(a:=RadixArgumentLayout.total(RadixJointInput.args lib));set(pin:=RadixCatalog.operands_size os).
 set(toks:=draw hold(RadixSliceRun.words(RadixSliceForest.operand_words f os)));set(marker:=draw hold(RadixSliceRun.rows f(RadixSliceRun.occurrences(RadixSliceForest.owned(RadixClassGroups.name f rs)AdaptiveMarker.marker pin)))).
 set(ax:=draw hold(RadixSliceRun.field f a));set(bound:=draw hold(RadixSliceRun.field f(a+pin+1)));set(rawA:=rename Old(RadixSliceFlow.word RadixPositionPorts.Dir(digits w a)):term label A);
 set(saved_:=rename Old(RadixSliceFlow.packed w lib mode m rs rr h bank o)).
 destruct(@atlas A f m rs os hold toks marker ax bound rawA saved_ Good Cap All)as[d[Run C0]];exists d;split;[|exact C0].
 change(place Old(RadixSliceFlow.output w lib mode m rs rr h bank o))with
 (equation(sourcec RadixSliceRows.Finished[draw hold(RadixSliceRun.words(rev(rev(RadixSliceForest.operand_words f os))));
 sourcec RadixSliceRows.Open[draw hold(RadixSliceRun.relative(digits f pin));draw hold(RadixSliceRun.relative(digits f(pin+1)));marker];
 draw hold(RadixSliceRun.owners f(rev(RadixSliceForest.owned_forest(RadixClassGroups.name f rs)os 0)));ax;bound])(node(Old(RadixSliceHost.C RadixSliceHost.Keep))[rawA;saved_])).
 rewrite rev_involutive,!row_word,forest_entries,<-map_rev;exact Run.
Qed.
Print Assumptions materialize.
Theorem positions {A:Set} w src mode(pt:term RadixBackendSyntax.label A)lib m rs rr ids(h bank o:term RadixJointNameHost.J.label A):
 let f:=S(S w)in let ts:=RadixJointBounds.forest lib in RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->
 RadixBackendSyntax.width_ok src pt->scoped_file lib=true->src<w->2<=w->2*RadixArgumentLayout.lib_size lib<=2^w->
 RadixInternKeys.valid f m rs->Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 exists d,RadixBackendWire.path pos table(place Old(place RadixSliceHost.Old(RadixPositionFlow.output w lib mode m rs rr h bank o)))d d
 (output w lib mode m rs rr h bank o) /\
 d<=(7*f+15)*length(RadixJointInput.tokens lib)+(65*f+146)*RadixCatalog.operands_size(RadixOperands.file_operands lib)+2*w+8*f+28.
Proof. intros f ts Rep Wd Sc Sw Two Space Good Names;destruct(@RadixSliceFlow.segment A w lib mode m rs rr ids h bank o Space Good Names)as[d[P C0]];
 destruct(@materialize A w src mode pt lib m rs rr ids h bank o Rep Wd Sc Sw Two Space Good Names)as[e[Q C1]].
 pose proof(@transfer _ A A Old(@var label A)RadixSliceHost.pos RadixSliceHost.table(fun _=>eq_refl)front_hit _ _ _ _ P)as Run;unfold graft in Run;rewrite !graph_id in Run.
 exists(d+e);split;[eapply RadixBackendWire.link;[exact Run|exact Q]|fold f in C0,C1;lia]. Qed.
Print Assumptions positions.
