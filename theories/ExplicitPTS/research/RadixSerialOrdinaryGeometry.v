From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec.
From PTSrk.ExplicitPTS.research Require RadixChoiceGeometry RadixMasterRaw RadixChoicePresence.
Import ListNotations.
Set Implicit Arguments.
Lemma operand_count ts:length ts<=RadixCatalog.operands_size ts.
Proof. induction ts as[|a ts IH];[reflexivity|];change(S(length ts)<=ClosedTarget.size a+RadixCatalog.operands_size ts);pose proof(RadixSliceForest.positive a);lia. Qed.
Lemma row_bound f rs pin ts:forall p,RadixChoiceBuild.mass(RadixChoiceSource.records f rs pin(RadixCatalog.located p ts))<=2*RadixCatalog.operands_size ts.
Proof. induction ts as[|t ts IH];intros p;[cbn;lia|].
 change(length(RadixForestRun.directory_contents f rs t p pin)+RadixChoiceBuild.mass(RadixChoiceSource.records f rs pin(RadixCatalog.located(p+ClosedTarget.size t)ts))<=2*(ClosedTarget.size t+RadixCatalog.operands_size ts)).
 rewrite RadixChoiceGeometry.size_rows;destruct(RadixCatalog.groups_size(OccurrenceViews.roots t p))as[_ B];rewrite OccurrenceViews.roots_count in B;
 specialize(IH(p+ClosedTarget.size t));pose proof(RadixSliceForest.positive t);unfold RadixChoiceGeometry.groups;lia. Qed.
Theorem file b ws lib m rs rr ids bank:let q:=length ws in let w:=NetBits.width(S b)q in let k:=S(S(S w))in let f:=S(S k)in
 let ts:=RadixJointBounds.forest lib in let os:=RadixOperands.file_operands lib in let pin:=RadixCatalog.operands_size os in
 Forall(fun x:list bool=>length x=w)ws->RadixBackendScope.accepted false ws=true->
 NetWords.regular(Nat.log2_up q)bank->NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q)->
 CompactRecords.parse(records(map number ws))=Some lib->scoped_file lib=true->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr->
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 let xs:=RadixChoicePresence.full f rs os in
 Forall(RadixForestCatalog.admissible f rs(RadixCapacity.cap pin))(RadixCatalog.located 0 os) /\
 Forall(fun t=>RadixChoiceGeometry.shown f rs t /\RadixChoiceGeometry.safe f t)ts /\
 S(length os)<2^f /\ length xs<=q /\RadixChoiceBuild.mass xs<=2*q /\2*q+1<2^f.
Proof. intros q w k f ts os pin Width OK Regular Words Parse Scoped Valid Roots Names xs.
 assert(Q:q<2^w)by(apply RadixMasterRaw.width_fits).
 destruct(@RadixPoolRaw.compact w ws bank Q Width Regular Words)as[g[d[_[Out _]]]];unfold RadixPoolRaw.located in Out;rewrite OK in Out.
 destruct Out as[lib'[m'[r'[roots'[ids'[Parse'[_[[pt[Rep Fit]] Rest]]]]]]]];assert(lib'=lib)by congruence;subst lib'.
 assert(L:RadixArgumentLayout.lib_size lib<=q)by(unfold RadixArgumentLayout.lib_size;rewrite(@RadixOperandRaw.node_count _ _ Parse);apply RadixBackendRelocate.word_bound).
 assert(Space:2*RadixArgumentLayout.lib_size lib<=2^k)by(unfold k;cbn[Nat.pow];lia).
 destruct(@RadixCatalogGeometry.file unit k w pt lib m rs ids Rep Fit Scoped ltac:(unfold k;lia)ltac:(unfold k;lia)Space Valid Names)as[Cap All].
 assert(Known:Forall(RadixChoiceGeometry.shown f rs)ts)by(exact(@RadixCatalogGeometry.known_names f m rs ts rr Valid Roots)).
 pose proof(@RadixJointBounds.tokens_fit unit k w pt lib Rep Fit Scoped ltac:(unfold k;lia)ltac:(unfold k;lia))as Safe;rewrite <-RadixJointBounds.forest_text in Safe;fold ts in Safe.
 assert(Pin:pin<=q)by(pose proof(RadixAtlasFields.pin_bound _ Parse)as P;rewrite length_map in P;exact P).
 assert(O:length os<=pin)by(apply operand_count);assert(F:2*q+1<2^f)by(unfold f,k;cbn[Nat.pow];lia).
 split;[exact All|split];[apply Forall_forall;intros t T;split;[exact(proj1(Forall_forall _ _)Known t T)|apply Forall_forall;intros u U;apply(proj1(Forall_forall _ _)Safe u),in_flat_map;exists t;auto]|].
 unfold xs;rewrite RadixChoicePresence.sizes;pose proof(@row_bound f rs pin os 0)as Rows;unfold RadixChoicePresence.full;fold pin;lia. Qed.
Print Assumptions file.
