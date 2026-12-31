From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryFileRows RadixOrdinaryFileExpr RadixOrdinaryFileGuard.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryGuardHost RadixOrdinaryPiFacts RadixOrdinaryPiPrelude.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma raw_product {U:Set} w f ts m rs ids synth t a b p(o:term RadixOrdinaryJobHost.label U):
 let z:=RadixPositionTable.position_db f rs ts in standard w f ts m rs ids synth->located ts a->located ts b->located ts p->exists yes d,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(middle w f rs(Product a b)(At p)synth t z o)d d(done_ yes synth t z o) /\(yes=true<->has_type(Product a b)=meaning p) /\d<=allowance f(Product a b)(At p).
Proof. intros z Banks A B P;pose proof(@certified w f ts m rs ids synth(Pi a b)Banks(conj A B))as Src;pose proof(@certified w f ts m rs ids synth(At p)Banks P)as Dst;destruct Banks as[Safe[Room[Valid[All[Exact[Reg _]]]]]];
 destruct(@RadixOrdinaryPiPrelude.select U f(RadixOrdinaryRecords.bank f ts)(row w f rs a)(row w f rs b)(row w f rs p)(value(Pi a b))(meaning p)synth t z o Src Dst)as[h[First C1]];
 destruct(@RadixOrdinaryPiFacts.compare_product U f synth m rs ts ids t(offset a)(offset b)(offset p)(AdaptiveMarker.embed(meaning a))(AdaptiveMarker.embed(meaning b))(AdaptiveMarker.embed(meaning p))o Safe(enough Room)Reg Valid All Exact A B P)as[yes[d[End[Law C2]]]];
 exists yes,(h+d);split;[eapply RadixBackendWire.link;[exact First|exact End]|];split;[rewrite Law;change(AdaptiveMarker.embed(ClosedTarget.node prod_tag(meaning a)(meaning b))=AdaptiveMarker.embed(meaning p)<->ClosedTarget.node prod_tag(meaning a)(meaning b)=meaning p);apply RadixOrdinaryLookup.unembed|cbn[allowance quick];lia]. Qed.
Definition all_fields w f t z rs s b:=RadixOrdinaryStageRun.good w f t z(physical w f rs s) /\RadixOrdinaryExprRun.valid w f t z(expr w f rs b).
Theorem job {U:Set} w f ts m rs ids synth t s b(o:term RadixOrdinaryJobHost.label U):
 let z:=RadixPositionTable.position_db f rs ts in standard w f ts m rs ids synth->references ts w s->locations ts b->all_fields w f t z rs s b->
 exists bit d,RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(begun w f rs s b synth t z o)d d(done_ bit synth t z o) /\
 (bit=true<->has_type s=value b) /\d<=31*w+105*f+242+allowance f s b.
Proof. intros z Banks Src Dst [Gs Gd];destruct(@RadixOrdinaryGuardHost.begin_ U w f(physical w f rs s)(expr w f rs b)synth t z o Gs Gd)as[h[First C1]];
 assert(Finish:exists bit d,RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(middle w f rs s b synth t z o)d d(done_ bit synth t z o) /\(bit=true<->has_type s=value b) /\d<=allowance f s b).
 { destruct s as[l j r|a v|a v|a spare];destruct Src as[X Y].
   - exact(@shifted U w f ts m rs ids synth t z l j r b o Banks X Y Dst).
   - destruct b as[p|p q];[exact(@raw_product U w f ts m rs ids synth t a v p o Banks X Y Dst)|exact(@virtual U w f ts m rs ids synth t z a v p q o Banks X Y Dst)].
   - exact(@applied U w f ts m rs ids synth t z a v b o Banks X Y Dst).
   - exact(@literal U w f ts m rs ids synth t z a spare b o Banks X Dst). }
 destruct Finish as[yes[d[End[Law C2]]]];exists yes,(h+d);split;[eapply RadixBackendWire.link;eassumption|split;[exact Law|lia]]. Qed.
Theorem ordinary_bound w s b:31*w+105*(w+5)+242+allowance(w+5)s b<=(100*100)*(1+ClosedTarget.size(value b))*(w+1).
Proof. unfold allowance;destruct(quick s b);unfold RadixOrdinaryGuardOps.bitcost;pose proof(RadixOrdinaryGuardMath.positive(value b));nia. Qed.
Theorem cached_bound w s b:quick s b=true->31*w+105*(w+5)+242+allowance(w+5)s b<=(12*100)*(w+1).
Proof. unfold allowance;intros ->;lia. Qed.
Print Assumptions job.
