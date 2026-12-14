From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactScope CompactMachine CompactViews CompactRecords ParallelJudgments RecordRequests NetVector PRAMNames.
From PTSrk.ExplicitPTS.research Require RadixResolveCorrect RadixPoolTyped RadixVerdictRows.
Import ListNotations.
Set Implicit Arguments.
Inductive job:=Guarded(b:bool)|Applied(body target:nat)(key:list bool)(closed_:bool).
Definition issued ts f rr(r:request)(j:job):=match r with
 |wants_type(descriptor _ (Some(beta b arg)))(statement_field _)t=>match j with
 |Applied i h key cl=>nth_error ts i=Some(AdaptiveMarker.mark 0 b) /\nth_error ts h=Some(AdaptiveMarker.embed t) /\
   key=RadixClassGroups.name f rr(AdaptiveMarker.embed arg) /\(cl=true <->closed 0 arg)
 |Guarded _=>False end
 |_=>j=Guarded(bit_of r)end.
Definition erase x:=match x with RadixResolveRun.Fixed b=>Guarded b|RadixResolveRun.Apply i j key cl _ _ _=>Applied i j key cl end.
Fixpoint stream {A:Set} f xs:RAMPortGraph.term RadixResolvePorts.label A:=match xs with []=>RadixResolvePorts.inp RadixResolvePorts.Nil[]
 |Guarded b::tl=>RadixResolvePorts.inp(RadixResolvePorts.Guard b)[stream f tl]
 |Applied i j key cl::tl=>RadixResolvePorts.inp(RadixResolvePorts.Applied cl)[RadixResolveWords.num RadixResolvePorts.Mem f i;
 RadixResolveWords.num RadixResolvePorts.Mem f j;RadixResolveWords.word RadixResolvePorts.Mem key;stream f tl]end.
Lemma same_input {A:Set} f xs:@stream A f(map erase xs)=RadixResolveRun.requests f xs.
Proof. induction xs as[|[b|i j k cl m l r]xs IH];[reflexivity|cbn[map erase stream RadixResolveRun.requests];now rewrite IH|cbn[map erase stream RadixResolveRun.requests];now rewrite IH]. Qed.
Lemma argument_site lib org b v d t:scoped_file lib=true->In(wants_type(descriptor org(Some(beta b v)))(statement_field d)t)(requests lib)->
 In(AdaptiveMarker.embed v)(flat_map RadixInternBank.roots(RadixJointBounds.forest lib)).
Proof. intros Scoped InR;apply In_nth_error in InR as[k At].
 destruct(@RadixPoolTyped.at_request lib k org b v d t At)as[src[arg[code[dst[i[h[_[_[_[_[Occ Eq]]]]]]]]]]].
 destruct(@RadixPositionTable.raw_token lib arg code Scoped Occ)as[j[_ E]];rewrite <-Eq,<-(RadixSpanBank.site_roots _ 0);apply in_map_iff;exists(AdaptiveMarker.embed(RecordRequests.erase code),j);split;[reflexivity|apply nth_error_In in E;exact E]. Qed.
Definition all_roots ts:=flat_map RadixInternBank.roots ts.
Lemma subtree_cert f m rr ts ids:RadixInternKeys.valid f m rr->
 Forall2(RadixInternKeys.has rr)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 Forall(RadixChoiceGeometry.safe f)ts->forall a,In a(all_roots ts)->RadixChoiceGeometry.shown f rr a /\RadixChoiceGeometry.safe f a.
Proof. intros V Named Safe a A.
 assert(R:map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts)=map(RadixInternKeys.encode f)(all_roots ts))by(unfold all_roots;rewrite <-(RadixSpanBank.site_roots ts 0),map_map;reflexivity).
 rewrite R in Named;split;[exact(proj1(Forall_forall _ _)(@RadixCatalogGeometry.known_names f m rr _ _ V Named)a A)|].
 apply in_flat_map in A as[t[T U]];apply(proj1(Forall_forall _ _)(@RadixInternBank.subtree_fields _ t(proj1(Forall_forall _ _)Safe t T))a U). Qed.
Lemma marker_site lib:In AdaptiveMarker.marker(all_roots(RadixJointBounds.forest lib)).
Proof. apply in_flat_map;exists AdaptiveMarker.marker;split;[unfold RadixJointBounds.forest;apply in_or_app;right;apply in_or_app;right;now left|now left]. Qed.
Definition pairbits old xs:=forallb(RadixVerdictRoots.agree old)(map RadixResolveCorrect.pair(RadixResolveRun.comparisons xs)).
Lemma bit_join old x xs:pairbits old(x::xs)=pairbits old[x] &&pairbits old xs.
Proof. destruct x;unfold pairbits;cbn[RadixResolveRun.comparisons map forallb];rewrite ?andb_true_r,?andb_assoc;reflexivity. Qed.
Section File.
Variables(f:nat)(m:RadixRAMTrie.trie)(rr:list RadixInternKeys.row)(lib:library)(cap q w:nat).
Local Abbreviation ts:=(RadixOperands.file_operands lib).
Local Abbreviation bank:=(RadixChoicePresence.lookup f rr ts).
Local Abbreviation mark:=(RadixClassGroups.name f rr AdaptiveMarker.marker).
Local Abbreviation valid:=(RadixResolveRun.condition f(fst bank)(snd bank)mark).
Local Abbreviation old:=(RadixChoiceApplication.old ts).
Local Abbreviation fits:=(RadixVerdictRoots.fits(RadixCatalogCost.field_bits w q)(RadixScatterNextInputs.field_for_words q)).
Hypotheses (V:RadixInternKeys.valid f m rr)(Adm:Forall(RadixForestCatalog.admissible f rr cap)(RadixCatalog.located 0 ts))
 (Room:S(length ts)<2^f)(Budget:RadixCatalog.operands_size ts<=q)(Scope:scoped_file lib=true)
 (Classes:forall a,In a(all_roots(RadixJointBounds.forest lib))->RadixChoiceGeometry.shown f rr a /\RadixChoiceGeometry.safe f a).
Definition wired job r:=exists x,erase x=job /\valid x /\pairbits old[x]=bit_of r /\Forall fits(map RadixResolveCorrect.pair(RadixResolveRun.comparisons[x])) /\
 (6*S q<2^f->Forall(RadixVerdictRoots.fits f f)(map RadixResolveCorrect.pair(RadixResolveRun.comparisons[x]))).
Lemma boolean r:wired(Guarded(bit_of r))r.
Proof. exists(RadixResolveRun.Fixed(bit_of r));split;[reflexivity|split;[exact I|split]].
 - change(RadixVerdictRoots.agree old(RadixVerdictFile.guard(bit_of r)) && true=bit_of r);now rewrite RadixVerdictFile.guard_exact,andb_true_r.
 - split;[constructor;[apply RadixVerdictBounds.guard_fits|constructor]|].
   intro Space;constructor;[destruct(bit_of r);unfold RadixVerdictRoots.fits;cbn;lia|constructor]. Qed.
Lemma one r j:In r(requests lib)->issued ts f rr r j->wired j r.
Proof. intros Is Iss;destruct r as[src|src dest t|a b|v];try(unfold issued in Iss;subst j;apply boolean).
 destruct src as[o [[a|n a|b v]|]|rk];try(unfold issued in Iss;subst j;apply boolean);destruct dest;try(unfold issued in Iss;subst j;apply boolean).
 destruct j as[u|i j key cl];[contradiction|];destruct Iss as[I[J[-> Closure]]].
 destruct(Classes _ (marker_site lib))as[M MS];destruct(Classes _ (@argument_site lib o b v _ t Scope Is))as[X XS].
 destruct(@RadixResolveCorrect.application f m rr ts cap V Adm Room i j b t v cl q w I J M MS X XS Budget)as[z[l[r[C[B F]]]]].
 exists(RadixResolveRun.Apply i j (RadixClassGroups.name f rr(AdaptiveMarker.embed v))cl z l r);split;[reflexivity|split;[exact C|split;[|exact F]]].
 unfold pairbits;rewrite B;assert(T:closed 0 t)by(eapply RadixAddressed.file_targets in Scope;exact(proj1(Forall_forall _ _)Scope _ Is)).
 assert(Cl:cl=(RadixAddressed.required_depth v=?0))by(apply Bool.eq_true_iff_eq;rewrite Closure,Nat.eqb_eq,<-(@RadixAddressed.required_exact v 0);lia).

 assert(Flag:RadixAddressed.contains_marker(AdaptiveMarker.mark 0 b)=nth i(RadixAddressed.body_flags ts)false)by(rewrite (@RadixAddressed.flag_at ts i b I),RadixAddressed.marked_presence;reflexivity).
 rewrite Flag,Cl,(@RadixAddressed.cached_application ts(RadixCatalog.prepare ts)i j b t v I);apply Bool.eq_true_iff_eq.
 rewrite(@RadixCatalog.catalog_application_exact ts i j b t v I J T);exact(iff_sym(proj1(borrowed_comparison(beta b v)t))). Qed.
Lemma combine rs jobs:incl rs(requests lib)->Forall2(issued ts f rr)rs jobs->exists checked,
 map erase checked=jobs /\Forall valid checked /\pairbits old checked=forallb bit_of rs /\
 Forall fits(map RadixResolveCorrect.pair(RadixResolveRun.comparisons checked)) /\
 (6*S q<2^f->Forall(RadixVerdictRoots.fits f f)(map RadixResolveCorrect.pair(RadixResolveRun.comparisons checked))).
Proof. intro Sub;induction 1 as[|r j rs jobs R Tail IH];[exists[];repeat constructor|].
 destruct(@one r j (Sub r(or_introl eq_refl)) R)as[x[E[C[B [F Raw]]]]].
 destruct(IH ltac:(intros z Z;apply Sub;now right))as[xs[Er[All[Bits [Fit Rest]]]]].
 exists(x::xs);split;[cbn;congruence|split;[now constructor|split;[rewrite bit_join,B,Bits;reflexivity|]]].
 assert(App:RadixResolveRun.comparisons(x::xs)=RadixResolveRun.comparisons[x]++RadixResolveRun.comparisons xs)by(destruct x;reflexivity).
 rewrite App,map_app;split;[apply Forall_app;auto|intro H;apply Forall_app;auto]. Qed.
End File.
Print Assumptions combine.
