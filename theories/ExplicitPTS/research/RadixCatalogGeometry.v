From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget CompactScope CompactRecords.
From PTSrk.ExplicitPTS.research Require RadixForestCatalog RadixClassGroups RadixCapacity RadixSliceFlow RadixJointBounds RadixPaddedGather.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma located_bound os:forall p t i,In(t,i)(RadixCatalog.located p os)->In t os /\ i+ClosedTarget.size t<=p+RadixCatalog.operands_size os.
Proof. induction os;intros p t i I;[contradiction|];destruct I as[Eq|I];[injection Eq as <- <-;split;[left;reflexivity|change(p+ClosedTarget.size a<=p+(ClosedTarget.size a+RadixCatalog.operands_size os));lia]|].
 destruct(IHos _ _ _ I);split;[now right|change(i+ClosedTarget.size t<=p+(ClosedTarget.size a+RadixCatalog.operands_size os));lia]. Qed.
Lemma known_names f m rr xs ids:RadixInternKeys.valid f m rr->Forall2(RadixInternKeys.has rr)(map(RadixInternKeys.encode f)xs)ids->
 Forall(fun t=>RadixInternKeys.has rr(RadixInternKeys.encode f t)(RadixClassGroups.name f rr t))xs.
Proof. intros Good;revert ids;induction xs;intros ids H;inversion H;subst;constructor;[erewrite RadixClassGroups.name_exact;eassumption|eapply IHxs;eassumption]. Qed.
Lemma child_names f rr t p:Forall(fun u=>RadixInternKeys.has rr(RadixInternKeys.encode f u)(RadixClassGroups.name f rr u))(RadixInternBank.roots t)->
 Forall2(RadixClassGroups.aligned f rr)(OccurrenceViews.roots t p)(RadixForestCatalog.names f rr t p).
Proof. rewrite(RadixInternBank.source_roots t p),Forall_map;unfold RadixForestCatalog.names;generalize(OccurrenceViews.roots t p)as sites;intro sites;
 induction 1;constructor;auto. Qed.
Lemma cap_covers pin:pin<RadixCapacity.cap pin.
Proof. unfold RadixCapacity.cap;pose proof(proj2(Nat.log2_up_le_pow2(S pin)(Nat.log2_up(S pin))ltac:(lia))(Nat.le_refl _));lia. Qed.
Theorem file {A:Set} w src(pt:RAMPortGraph.term RadixBackendSyntax.label A) lib m rr ids:
 let f:=S(S w) in let joint:=RadixJointBounds.forest lib in let os:=RadixOperands.file_operands lib in let pin:=RadixCatalog.operands_size os in
 RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->RadixBackendSyntax.width_ok src pt->scoped_file lib=true->src<w->2<=w->
 2*RadixArgumentLayout.lib_size lib<=2^w->RadixInternKeys.valid f m rr->
 Forall2(RadixInternKeys.has rr)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 joint))ids->
 RadixCapacity.cap pin<2^f /\ Forall(RadixForestCatalog.admissible f rr(RadixCapacity.cap pin))(RadixCatalog.located 0 os).
Proof. intros f joint os pin Rep Wd Sc Sw Two Space Good Names.
 assert(Prefix:pin+1<=length(RadixJointInput.tokens lib)).
 { unfold RadixJointInput.tokens,RadixJointInput.operands,RadixCatalog.catalog_text;rewrite !length_app,RadixCatalog.flat_prefix_length;fold os pin;
   cbn[AdaptiveMarker.marker prefix length];lia. }
 assert(Size:pin+1<=3*RadixArgumentLayout.lib_size lib+1)by(eapply Nat.le_trans;[exact Prefix|apply RadixJointBounds.tokens_length]).
 assert(Cap:RadixCapacity.cap pin<2^f).
 { pose proof(RadixPaddedGather.power_cover pin);assert(4<=2^w)by(change(2^2<=2^w);apply Nat.pow_le_mono_r;lia);
   unfold RadixCapacity.cap,f;cbn[Nat.pow];lia. }
 split;[exact Cap|];apply Forall_forall;intros[t i]Elt;destruct(@located_bound os 0 t i Elt)as[Elem Upper].
 assert(InJoint:In t joint)by(unfold joint,RadixJointBounds.forest;apply in_or_app;right;apply in_or_app;now left).
 assert(Enc:map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 joint)=map(RadixInternKeys.encode f)(flat_map RadixInternBank.roots joint)).
 { rewrite <-(RadixSpanBank.site_roots joint 0),map_map;reflexivity. }
 rewrite Enc in Names;pose proof(@known_names f m rr _ _ Good Names)as KN.
 pose proof(@RadixJointBounds.tokens_fit A w src pt lib Rep Wd Sc Sw Two)as Safe;rewrite <-RadixJointBounds.forest_text in Safe.
 pose proof(cap_covers pin)as Cover;fold os pin in Upper;cbn[Nat.add]in Upper;split.
 - apply child_names,Forall_forall;intros u InU;apply(proj1(Forall_forall _ _)KN),in_flat_map;exists t;auto.
 - split;[apply Forall_forall;intros z InZ;apply(proj1(Forall_forall _ _)Safe),in_flat_map;exists t;auto|].
   split;[lia|pose proof(@RadixCatalog.member_size t os Elem)as U;fold pin in U;lia]. Qed.
Print Assumptions file.
