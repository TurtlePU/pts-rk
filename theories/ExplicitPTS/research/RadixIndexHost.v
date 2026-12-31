From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixResolveHost RadixIndexJoin.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Host.
Variable b:nat.
Local Abbreviation r:=(@RadixResolveHost.resolve b).
Local Abbreviation m:=(@RadixResolveHost.main b).
Local Abbreviation extend:=(@RadixIndexJoin.Old(RadixResolveHost.label b)).
Definition resources:=m(@RadixVerdictExecute.Base b(RadixExecutePorts.Resources b)).
Definition advance:=m(@RadixVerdictExecute.Base b(RadixExecutePorts.Advance b)).
Definition see (x:RadixResolveHost.label b):=match x with
 |RadixPortUnion.Left(@RadixVerdictExecute.Base _ (@RadixExecutePorts.Resources _))=>Some RadixIndexJoin.Resources
 |RadixPortUnion.Left(@RadixVerdictExecute.Base _ (@RadixExecutePorts.Advance _))=>Some RadixIndexJoin.Advance
 |RadixPortUnion.Right p=>RadixIndexJoin.view p|_=>None end.
Lemma reflected p:see(r p)=RadixIndexJoin.view p.
Proof. destruct p as[[[d|t|c]|c]|d|d|c];try reflexivity;destruct d;try destruct k;reflexivity. Qed.
Lemma actual s t:see s=Some t->RadixIndexJoin.from r resources advance t=s.
Proof. destruct s as[[[e|c| | |]|d|e|c]|p];try discriminate;try(intros E;injection E as <-;reflexivity).
 destruct p as[[[d|t0|c]|c]|d|d|c];try discriminate;destruct c;try discriminate;intros E;injection E as <-;reflexivity. Qed.
Lemma polarity p:RadixResolveHost.pos(r p)=RadixResolvePorts.pos p.
Proof. apply(@RadixPortUnion.installed_pol _ _ (@RadixResolveHost.provide b) _ _ (@RadixResolveHost.pol b)). Qed.
Lemma arity p:RadixResolveHost.aux(r p)=RadixResolvePorts.aux p.
Proof. apply(@RadixPortUnion.installed_aux _ _ (@RadixResolveHost.provide b) _ _ (@RadixResolveHost.ar b)). Qed.
Definition label:=@RadixIndexJoin.label(RadixResolveHost.label b).
Definition socket:=RadixIndexJoin.socket r resources advance.
Definition source x:=extend(m(@RadixVerdictExecute.source b x)).
Definition master x:=extend(m(@RadixVerdictExecute.master b x)).
Definition native x:=extend(m(@RadixVerdictExecute.native b x)).
Definition pos:=RadixIndexJoin.pos(@RadixResolveHost.pos b).
Definition aux:=RadixIndexJoin.aux(@RadixResolveHost.aux b).
Definition table:=RadixIndexJoin.table r resources advance see (@RadixResolveHost.table b).
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. apply(@RadixIndexJoin.signature _ r resources advance see _ _ _ actual polarity arity eq_refl eq_refl eq_refl eq_refl (24+S b));[apply RadixResolveHost.signature|lia]. Qed.
Lemma socket_pol s:pos(socket s)=RadixIndexSocket.pos s.
Proof. destruct s as[p|c];[apply polarity|destruct c;reflexivity]. Qed.
Lemma socket_hit p n g:RadixIndexSocket.table p n=Some g->table(socket p)(socket n)=Some(place socket g).
Proof. apply(@RadixIndexJoin.installed _ r resources advance see _ reflected eq_refl eq_refl (@RadixResolveHost.inherited b) eq_refl). Qed.
Lemma keep p n g:RadixVerdictExecute.table p n=Some g->table(extend(m p))(extend(m n))=Some(place(fun x=>extend(m x))g).
Proof. intro P;pose proof(@RadixIndexJoin.old_hit _ r resources advance see (@RadixResolveHost.table b)(m p)(m n)(place m g))as H;
 assert(R:RadixResolveHost.table(m p)(m n)=Some(place m g))by(change(option_map(place m)(RadixVerdictExecute.table p n)=Some(place m g));now rewrite P);specialize(H R);now rewrite place_twice in H. Qed.
Lemma source_hit p n g:RadixMasterFeed.table p n=Some g->table(source p)(source n)=Some(place source g).
Proof. intro G;pose proof(@keep _ _ _ (@RadixVerdictExecute.source_hit b p n g G))as H;now rewrite place_twice in H. Qed.
Lemma master_table p n:table(master p)(master n)=option_map(place master)(RadixScatterNextMaster.table p n).
Proof. unfold table,master;cbn[RadixIndexJoin.table];unfold RadixResolveHost.table,RadixResolveHost.main;rewrite RadixPortUnion.original,RadixVerdictExecute.master_table;
 destruct(RadixScatterNextMaster.table p n);cbn[option_map];[rewrite !place_twice|];reflexivity. Qed.
Lemma native_table p n:table(native p)(native n)=option_map(place native)(RadixLevelHost.table p n).
Proof. unfold table,native;cbn[RadixIndexJoin.table];rewrite RadixResolveHost.native;destruct(RadixLevelHost.table p n);cbn[option_map];[rewrite !place_twice|];reflexivity. Qed.
End Host.
Print Assumptions signature.
