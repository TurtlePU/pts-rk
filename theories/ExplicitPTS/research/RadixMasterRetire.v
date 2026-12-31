From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixMasterErase RadixMasterSpace RadixStoreErase RadixPositiveErase RadixPositiveSpace RadixMasterFeed RadixScatterNextMaster RadixScatterNextMasterJob RadixMasterSocket RadixCatalogCost RadixCatalog RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Socket.
Context {T:Set}(b:nat)(j:RadixMasterFeed.label b->T)(i:RadixScatterNextMaster.symbol->T)(tag:RadixPositiveErase.op->T)
 (p:T->bool)(a:T->nat)(table:T->T->option(graph@{Set Set Set Set} T nat))(cap:nat).
Hypotheses (fp:forall x,p(j x)=RadixMasterFeed.pos x)(fa:forall x,a(j x)=RadixMasterFeed.aux x)
 (mp:forall x,p(i x)=RadixScatterNextMaster.positive x)(ma:forall x,a(i x)=RadixScatterNextMaster.arity x)
 (pol:forall x,p(tag x)=RadixPositiveErase.polarity x)
 (collect:forall x,p x=true->a x<=cap->table x(tag RadixPositiveErase.Erase)=Some(RadixPositiveErase.template tag(a x)))
 (resume:table(tag RadixPositiveErase.Done)(tag RadixPositiveErase.Pending)=Some(RadixPositiveErase.restart tag)).
Definition material q lib m rs rr bank:=let os:=RadixOperands.file_operands lib in let f:=RadixScatterNextInputs.field_for_words q in
 rename i(@RadixScatterNextMasterJob.source unit f(length(RadixCatalog.catalog_bank os))(RadixCatalog.padded_atlas os)(repeat false(NetBits.width(S b)q)))::
 map(rename j)(RadixMasterErase.retained b q lib m rs rr bank).
Lemma safe q lib m rs rr bank:4<=cap->Forall(fun x=>RadixPositiveErase.owned p a cap x=true)(material q lib m rs rr bank).
Proof. intro Lim;unfold material;constructor.
 - eapply RadixStoreErase.weaken;[exact Lim|];eapply RadixStoreErase.lift;[apply mp|apply ma|apply RadixMasterErase.package].
 - rewrite Forall_map,Forall_forall;intros x I;eapply RadixStoreErase.weaken;[exact Lim|];eapply RadixStoreErase.lift;[apply fp|apply fa|];apply (proj1(forallb_forall _ _)(RadixMasterErase.retained_owned b q lib m rs rr bank) x I). Qed.
Lemma cost q lib m rs rr bank n:RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n->
 RadixPositiveSpace.total(map agents(material q lib m rs rr bank))<=160*(q+1)*(NetBits.width(S b)q+5)+RadixMasterSpace.raw_cap b n.
Proof. intros Fit Space;unfold material,RadixPositiveSpace.total;cbn [map fold_right];rewrite count_ports,map_map.
 pose proof(@RadixMasterErase.package_bound unit (S b) q (RadixOperands.file_operands lib)(repeat false(NetBits.width(S b)q))ltac:(lia)Fit(repeat_length _ _))as Pack.
 assert(Weights:forall xs:list(term(RadixMasterFeed.label b)unit),map(fun x=>agents(rename j x))xs=map agents xs)by(intro xs;apply map_ext;intro x;apply count_ports).
 rewrite Weights;pose proof(RadixMasterErase.retained_mass b q lib m rs rr bank)as Spares;cbv zeta in Pack;apply Nat.add_le_mono;[exact Pack|exact(Nat.le_trans _ _ _ Spares Space)]. Qed.
(** [left] identifies still-owned fields that are routed into another physical
    phase. Each term in [used] is relinquished exactly once. *)
Theorem release q lib m rs rr bank n used left(o:term T unit):4<=cap->RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n->
 Permutation(used++left)(material q lib m rs rr bank)->
 exists d,RadixScatterNextLinearTrace.line p table(RadixPositiveErase.batch tag used o)d(RadixPositiveErase.ran tag o) /\
 d<=2*(160*(q+1)*(NetBits.width(S b)q+5)+RadixMasterSpace.raw_cap b n).
Proof. intros Lim Fit Space Perm;pose proof(@safe q lib m rs rr bank Lim)as Good.
 assert(Owned:forallb(RadixPositiveErase.owned p a cap)used=true)by(apply forallb_forall;intros x I;apply (proj1(Forall_forall _ _)Good);eapply Permutation_in;[exact Perm|apply in_or_app;auto]).
 destruct(@RadixPositiveErase.retire T tag p a table cap pol collect resume unit used o Owned)as[d[Run Equal]].
 pose proof(@cost q lib m rs rr bank n Fit Space)as Budget;pose proof(RadixPositiveSpace.order(Permutation_map agents Perm))as Size.
 rewrite map_app,RadixPositiveSpace.cat in Size;exists d;split;[exact Run|unfold RadixPositiveSpace.total in *;lia]. Qed.
End Socket.
Print Assumptions release.
