From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactScope CompactMachine CompactRecords ParallelJudgments NetVector RecordCodec PRAMBudget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixFileDemands RadixCatalogRun RadixVerdictRows.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma count xs:length(RadixResolveRun.comparisons xs)<=2*length xs.
Proof. induction xs as[|[b|i j k cl m l r]xs IH];cbn[RadixResolveRun.comparisons length];lia. Qed.
Lemma raw_ok f row:RadixVerdictRoots.fits f f(RadixResolveCorrect.pair row)->RadixVerdictRows.ok f row.
Proof. destruct row as[[l|i l][r|j r]];unfold RadixVerdictRows.ok,RadixVerdictRows.facts,RadixResolveCorrect.pair,RadixResolveCorrect.root,RadixVerdictRoots.fits;
 cbn[fst snd RadixVerdictRows.extent RadixVerdictRoots.extent_of RadixVerdictRoots.site_of RadixLevelGather.site_limit];rewrite ?Nat.max_0_r;tauto. Qed.
Lemma same_answers {A}(fn:A->bool)xs ys:Permutation xs ys->forallb fn xs=forallb fn ys.
Proof. intro P;apply Bool.eq_true_iff_eq;rewrite !forallb_forall;split;intros H x X;apply H;[eapply Permutation_in;[apply Permutation_sym;exact P|exact X]|eapply Permutation_in;eassumption]. Qed.
Lemma issued_length {A B}(r:A->B->Prop)xs ys:Forall2 r xs ys->length xs=length ys.
Proof. induction 1;cbn;congruence. Qed.
Lemma requests_fit ws lib:CompactRecords.parse(RecordCodec.records ws)=Some lib->length(requests lib)<=length ws.
Proof. intro P;pose proof(@CompactRecords.parse_storage _ _ P)as S;unfold RecordCodec.records in S;rewrite length_map,length_seq in S.
 pose proof(PRAMBudget.file_requests lib);pose proof(Nat.mul_div_le (length ws) 4 ltac:(lia));lia. Qed.
Definition entry {A:Set} f jobs l r marker(o:term RadixResolvePorts.label A):=RadixResolvePorts.go(RadixFileDemands.stream f(RadixFileDemands.Guarded true::jobs))
 (RadixResolveWords.memory l)(RadixResolveWords.memory r)(RadixResolveWords.word RadixResolvePorts.Mem marker)(RadixResolveWords.num RadixResolvePorts.Mem f 0)o.
Section File.
Variables (f:nat)(m:RadixRAMTrie.trie)(rr:list RadixInternKeys.row)(lib:library)(cap q w:nat).
Local Abbreviation ts:=(RadixOperands.file_operands lib).
Local Abbreviation bank:=(RadixChoicePresence.lookup f rr ts).
Local Abbreviation marker:=(RadixClassGroups.name f rr AdaptiveMarker.marker).
Local Abbreviation old:=(RadixChoiceApplication.old ts).
Local Abbreviation fits:=(RadixVerdictRoots.fits(RadixCatalogCost.field_bits w q)(RadixScatterNextInputs.field_for_words q)).
Theorem resolve {A:Set} rs jobs(o:term RadixResolvePorts.label A):RadixInternKeys.valid f m rr->
 Forall(RadixForestCatalog.admissible f rr cap)(RadixCatalog.located 0 ts)->S(length ts)<2^f->RadixCatalog.operands_size ts<=q->scoped_file lib=true->
 (forall a,In a(RadixFileDemands.all_roots(RadixJointBounds.forest lib))->RadixChoiceGeometry.shown f rr a /\RadixChoiceGeometry.safe f a)->
 6*S q<2^f->length(requests lib)<=q->RadixChoiceIndex.valid f bank->
 Permutation rs(requests lib)->Forall2(RadixFileDemands.issued ts f rr)rs jobs->exists rows d,
 RadixBackendWire.path RadixResolvePorts.pos RadixResolvePorts.table(entry f jobs(fst bank)(snd bank)marker o)d d(RadixResolveRun.done_ f rows(fst bank)(snd bank)marker o) /\
 forallb(RadixVerdictRoots.agree old)(map RadixResolveCorrect.pair rows)=CompactScope.check lib /\
 Forall fits(map RadixResolveCorrect.pair rows) /\Forall(RadixVerdictRows.ok f)rows /\0<length rows<=RadixCatalogRun.size_bound q /\d<=(91*f+154)*(q+1)+1.
Proof. intros V Adm Room Budget Scope Classes Space Cost DB Perm Iss.
 assert(Sub:incl rs(requests lib))by(intros t InT;eapply Permutation_in;eassumption).
 destruct(@RadixFileDemands.combine f m rr lib cap q w V Adm Room Budget Scope Classes rs jobs Sub Iss)as[xs[Er[All[B[F Raw]]]]].
 set(zs:=RadixResolveRun.Fixed true::xs);set(rows:=RadixResolveRun.comparisons zs).
 assert(Valid:Forall(RadixResolveRun.condition f(fst bank)(snd bank)marker)zs)by(constructor;[exact I|exact All]).
 destruct(@RadixResolveRun.resolve A f _ _ marker zs DB Valid o)as[d[P C]].
 assert(J:length xs=length jobs)by(rewrite <-Er,length_map;reflexivity).
 assert(L:length xs<=q)by(pose proof(Permutation_length Perm);pose proof(issued_length Iss);lia).
 exists rows,d;split.
 - unfold RadixResolveRun.enter in P;rewrite <-RadixFileDemands.same_input in P;unfold zs in P;cbn[map RadixFileDemands.erase]in P;rewrite Er in P;exact P.
 - assert(Pass:RadixFileDemands.pairbits old[RadixResolveRun.Fixed true]=true)by(change(RadixVerdictRoots.agree old(RadixVerdictFile.guard true)&&true=true);now rewrite RadixVerdictFile.guard_exact).
   split;[change(RadixFileDemands.pairbits old(RadixResolveRun.Fixed true::xs)=CompactScope.check lib);rewrite RadixFileDemands.bit_join,Pass,B,(@same_answers _ bit_of _ _ Perm);
   unfold CompactScope.check;rewrite scope_pass_exact,Scope,(proj2(proj2(file_independence lib)));reflexivity|].
   split;[constructor;[apply RadixVerdictBounds.guard_fits|exact F]|split].
   + constructor;[unfold RadixVerdictRows.ok,RadixVerdictRows.facts;cbn;lia|].
     specialize(Raw Space);rewrite Forall_map in Raw;apply Forall_forall;intros row H;apply raw_ok;exact(proj1(Forall_forall _ _)Raw row H).
   + pose proof(count xs)as Count;split.
     * change(0<S(length(RadixResolveRun.comparisons xs))<=2+7*q);split;lia.
     * change(d<=(91*f+154)*S(length xs)+1)in C;eapply Nat.le_trans;[exact C|apply Nat.add_le_mono_r,Nat.mul_le_mono_l;lia]. Qed.
End File.
Print Assumptions resolve.
