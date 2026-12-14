From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector Intervals ClosedTarget.
From PTSrk.ExplicitPTS.research Require RadixResolveRun RadixChoicePresence RadixChoiceApplication RadixVerdictBounds.
Import ListNotations.
Set Implicit Arguments.
Definition root x:=match x with RadixVerdictWire.guard n=>RadixVerdictRoots.Root(SparseViewNames.Original 0)n
 |RadixVerdictWire.window i n=>RadixVerdictRoots.Root(SparseViewNames.Window i 0)n end.
Definition pair(x:RadixVerdictWire.pairing):RadixVerdictRoots.pair:=(root(fst x),root(snd x)).
Section File.
Variables (f:nat)(m:RadixRAMTrie.trie)(rr:list RadixInternKeys.row)(ts:list tree)(cap:nat).
Hypotheses (Valid:RadixInternKeys.valid f m rr)
 (Safe:Forall(RadixForestCatalog.admissible f rr cap)(RadixCatalog.located 0 ts))
 (Room:S(length ts)<2^f).
Local Abbreviation store:=(RadixChoicePresence.lookup f rr ts).
Local Abbreviation class_ := (RadixClassGroups.name f rr).
Lemma select i t arg:nth_error ts i=Some t->RadixChoiceGeometry.shown f rr(AdaptiveMarker.embed arg)->RadixChoiceGeometry.safe f(AdaptiveMarker.embed arg)->
 exists p,RadixResolveWords.denotes f(fst store)(snd store)i(class_(AdaptiveMarker.embed arg))p /\
 root(RadixResolveRun.window p)=RadixVerdictCatalog.entry ts(i,arg).
Proof. intros At Known Fit;destruct(@RadixCatalog.locate_input ts 0 i t At)as[start L].
 set(xs:=RadixChoicePresence.full f rr ts);assert(W:length xs<2^f)by(unfold xs;rewrite RadixChoicePresence.sizes;lia).
 destruct(@RadixChoicePresence.operand f m rr ts cap i t start _ (AdaptiveMarker.embed arg)Valid Safe W L Known Fit eq_refl)as[p[D[_[Id Len]]]].
 pose proof(@RadixChoiceGeometry.next_dir f rr (RadixCatalog.operands_size ts)(RadixCatalog.located 0 ts)0 i t start L)as Dir;cbn[Nat.add]in Dir.
 pose proof(@RadixCatalog.chosen_view(RadixCatalog.operands_size ts)t start arg)as View.
 unfold RadixChoiceGeometry.groups in Len;rewrite nth_error_map,View in Len;injection Len as Size. exists p;split;[exact D|].
 rewrite(@RadixCatalogChoice.entry_window ts i t start arg (RadixChoicePresence.before xs i)(fst(RadixResolveWords.value p))L Dir Id),Size;reflexivity. Qed.

Lemma marker_at i t:nth_error ts i=Some t->RadixChoiceGeometry.shown f rr AdaptiveMarker.marker->RadixChoiceGeometry.safe f AdaptiveMarker.marker->
 exists p,RadixResolveWords.denotes f(fst store)(snd store)i(class_ AdaptiveMarker.marker)p /\RadixResolveWords.hit p=RadixAddressed.contains_marker t.
Proof. intros At Known Fit;destruct(@RadixCatalog.locate_input ts 0 i t At)as[start L].
 assert(W:length(RadixChoicePresence.full f rr ts)<2^f)by(rewrite RadixChoicePresence.sizes;lia).
 destruct(@RadixChoicePresence.operand f m rr ts cap i t start _ AdaptiveMarker.marker Valid Safe W L Known Fit eq_refl)as[p[D[Flag _]]].
 exists p;split;[exact D|apply Bool.eq_true_iff_eq;rewrite Flag,(RadixChoiceApplication.marker_roots t start),<-RadixInternBank.source_roots;reflexivity]. Qed.

Theorem application i j b t v closed q w :
 nth_error ts i=Some(AdaptiveMarker.mark 0 b)->nth_error ts j=Some(AdaptiveMarker.embed t)->
 RadixChoiceGeometry.shown f rr AdaptiveMarker.marker->RadixChoiceGeometry.safe f AdaptiveMarker.marker->
 RadixChoiceGeometry.shown f rr(AdaptiveMarker.embed v)->RadixChoiceGeometry.safe f(AdaptiveMarker.embed v)->
 RadixCatalog.operands_size ts<=q->
 let marker:=class_ AdaptiveMarker.marker in let key:=class_(AdaptiveMarker.embed v) in let old:=RadixChoiceApplication.old ts in
 exists m p s, let test:=RadixResolveRun.Apply i j key closed m p s in let pairs:=map pair(RadixResolveRun.comparisons[test]) in
 RadixResolveRun.condition f(fst store)(snd store)marker test /\
 forallb(RadixVerdictRoots.agree old)pairs=RadixAddressed.flagged_application(RadixCatalog.prepare ts)i j v(RadixAddressed.contains_marker(AdaptiveMarker.mark 0 b))closed /\
 Forall(RadixVerdictRoots.fits(RadixCatalogCost.field_bits w q)(RadixScatterNextInputs.field_for_words q))pairs /\
 (6*S q<2^f->Forall(RadixVerdictRoots.fits f f)pairs).
Proof. intros I J M MS X XS Budget marker key old;destruct(@marker_at i _ I M MS)as[z[Z Flag]].
 destruct(@select i _ v I X XS)as[p[P Left]],(@select j _ v J X XS)as[s[S0 Right]].
 assert(Bi:i<length ts)by(apply nth_error_Some;congruence);assert(Bj:j<length ts)by(apply nth_error_Some;congruence).
 exists z,p,s;cbn zeta;split;[repeat first[assumption|split];lia|].
 set(flag:=RadixAddressed.contains_marker(AdaptiveMarker.mark 0 b));set(pass:=closed || negb flag).
 assert(Pairs:map pair(RadixResolveRun.comparisons[RadixResolveRun.Apply i j key closed z p s])=[RadixVerdictFile.selected ts i j v;RadixVerdictFile.guard pass]).
 { change((root(RadixResolveRun.window p),root(RadixResolveRun.window s))::RadixVerdictFile.guard(closed || negb(RadixResolveWords.hit z))::[]=[RadixVerdictFile.selected ts i j v;RadixVerdictFile.guard pass]).
   rewrite Left,Right,Flag;reflexivity. }
 rewrite Pairs.
 split.
 - cbn[forallb];rewrite RadixVerdictFile.guard_exact,andb_true_r;pose proof(@RadixChoiceApplication.application ts i j b t v closed I J)as E;fold old flag in E.
   unfold RadixChoiceApplication.row in E;unfold pass;destruct flag,closed;cbn[orb negb andb]in *;rewrite ?andb_true_r,?andb_false_r;try exact E;reflexivity.
 - split;[constructor;[apply RadixVerdictBounds.selection_fits;assumption|constructor;[apply RadixVerdictBounds.guard_fits|constructor]]|].
   intro Fits;constructor.
   + destruct(@RadixVerdictBounds.selected_bounds ts(i,v)Bi)as[L1 P1],(@RadixVerdictBounds.selected_bounds ts(j,v)Bj)as[L2 P2].
     unfold RadixVerdictFile.selected,RadixVerdictCatalog.pair_entry,RadixVerdictRoots.fits;cbn[fst snd];lia.
   + constructor;[destruct pass;unfold RadixVerdictFile.guard,RadixVerdictRoots.fits;cbn[fst snd RadixVerdictRoots.extent_of RadixVerdictRoots.site_of RadixLevelGather.site_limit];lia|constructor]. Qed.
End File.
Print Assumptions application.
