From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixLevel RadixRankBits RadixAdjacent RadixReplyTraversal RadixDenseRows.
From PTSrk.ExplicitPTS.research Require RadixInstalledRank RadixInstalledKeys RadixOpenPorts RadixPorts RadixScatter RadixRankPorts RadixSortedRead RadixAdjacentPorts RadixDensePorts RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation Adj:=RadixLevelHost.Adj.
Local Abbreviation R:=RadixAdjacentPorts.R.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation sort:=RadixLevelHost.sort.
Definition rank s:=Adj(R s).
Lemma rank_table p n:rules(rank p)(rank n)=option_map(place rank)(RadixRankPorts.table p n).
Proof. destruct p,n;repeat match goal with b:bool|-_=>destruct b|m:RadixRankPorts.mode|-_=>destruct m|k:RadixRankPorts.frame|-_=>destruct k end;reflexivity. Qed.
Definition marker {A:Set} w f (o:term sym A):=node(Adj RadixAdjacentPorts.StartKeys)[RadixInstalledKeys.counter Adj w;
 node(Adj RadixAdjacentPorts.StartRank)[RadixInstalledRank.counter rank f;o]].
Definition ranked {A:Set} t (o:term sym A):=equation(RadixInstalledRank.value rank t)o.

Lemma bits_ready bs : RadixOpenPorts.lit rank (RadixRankPorts.bits bs)=
 RadixOpenPorts.lit Adj (RadixAdjacentPorts.bytes bs).
Proof. induction bs;cbn;[reflexivity|now rewrite IHbs]. Qed.
Lemma tree_ready t: RadixOpenPorts.lit rank (RadixRankPorts.tree (seed(RadixDensePorts.flags t)))=
 RadixOpenPorts.lit Adj(RadixAdjacentPorts.base t).
Proof. unfold RadixDensePorts.flags;induction t as [[b bs]|l L r R'];cbn [RadixSortedRead.rmap swap_flag fst snd seed RadixRankPorts.tree RadixOpenPorts.lit RadixAdjacentPorts.base map];rewrite ?bits_ready;cbn;try reflexivity;now rewrite L,R'. Qed.
Lemma bits_sorted {A:Set} bs:rename sort (@RadixPorts.bits A bs)=material(RadixOpenPorts.lit Adj(RadixAdjacentPorts.bytes bs)).
Proof. induction bs;cbn;[reflexivity|now rewrite IHbs]. Qed.
Lemma tree_sorted {A:Set} r:Forall (fun p=>fst p=[]) (seq_of r)->
 rename sort (@RadixPorts.tree A r)=RadixInstalledKeys.value Adj (RadixDensePorts.decoded r).
Proof.
 unfold RadixDensePorts.decoded,RadixInstalledKeys.value;induction r as [[k x]|l L r R'];intro E.
 - inversion E as [|? ? C _];cbn [fst] in C;subst k.
   cbn [RadixPorts.tree RadixSortedRead.rmap RadixAdjacentPorts.base snd rename map material RadixOpenPorts.lit].
   rewrite !bits_sorted;reflexivity.
 - cbn [seq_of] in E;apply Forall_app in E as [El Er].
   cbn [RadixPorts.tree RadixPorts.fork_term RadixSortedRead.rmap RadixAdjacentPorts.base rename map material RadixOpenPorts.lit].
   now rewrite L,R' by assumption.
Qed.
Lemma after_passes (t:RadixRankBits.bank (list bool)) f:RadixRankPorts.leaves (Nat.iter f (@RadixRankBits.pass _) t)=RadixRankPorts.leaves t /\
 RadixRankPorts.height (Nat.iter f (@RadixRankBits.pass _) t)=RadixRankPorts.height t.
Proof. induction f;[split;reflexivity|]. rewrite Nat.iter_succ.
 set (x:=Nat.iter f (@RadixRankBits.pass _) t) in *.
 destruct (RadixRankPorts.sweep_shape x false)as [K [H _]],(RadixRankPorts.sweep_shape(snd(RadixRankBits.up x))false)as [_ [_ [L D]]].
 unfold RadixRankBits.pass;now rewrite L,D,K,H.
Qed.
Section Records.
Context {X:Set}(key payload:X->list bool).
Definition entry {A:Set} w f t(o:term sym A):=RadixScatter.scatter_start sort w
 (Some(RadixSortedRead.rmap (coded key payload) t)) (marker w f o).
Theorem verified_rank {A:Set} w f t (o:term sym A):
 Forall(fun x=>length(key x)=w)(seq_of t)->leaves t<=2^f ->
 exists final d c,RAMPortTrace.path pos rules (entry w f t o) d c (ranked final o) /\
 RadixRankBits.result final=map (strip payload)(label_rows (RadixOrder.value key)(sorted_values key w (seq_of t))0) /\
 width final f /\ RadixRankPorts.leaves final=leaves t /\ RadixRankPorts.height final<=height t+w /\
 d<=6+(w+f+1)*(10*(height t+w)+13) /\ c<=6+(w+f)*(16*leaves t+4).
Proof.
 intros W Fit;set (xs:=seq_of t);set (ys:=sorted_values key w xs).
 set (b:=Some(RadixSortedRead.rmap (coded key payload) t)).
 destruct (@RadixScatter.scatter_run sym sort pos rules (fun s=>RadixDensePorts.sort_polar s) RadixLevelHost.sort_table A w b (marker w f o)) as [d [v [Go [D V]]]].
 pose proof (RadixSortedRead.iter_shape w b) as [Count H];fold (RadixScatter.returned w b) in Count,H.
 destruct (RadixSortedRead.mapped_shape (coded key payload) t) as [K T].
 cbn [b opt_leaves opt_height] in Count,H,D,V.
 assert (Ct:opt_leaves(RadixScatter.returned w b)=RadixPartition.leaves t) by (etransitivity;[exact Count|exact K]).
 assert (Ht:opt_height(RadixScatter.returned w b)<=RadixPartition.height t+w).
 { eapply Nat.le_trans;[exact H|];apply Nat.add_le_mono_r,Nat.eq_le_incl,T. }
 assert (VD:v<=1+w*(5*RadixPartition.leaves t+3)).
 { eapply Nat.le_trans;[exact(proj2 V)|];repeat (first [apply Nat.add_le_mono_l|apply Nat.add_le_mono_r|apply Nat.mul_le_mono_l]);apply Nat.eq_le_incl;exact K. }
 assert (DD:d<=1+w*(3*(RadixPartition.height t+w)+4)).
 { eapply Nat.le_trans;[exact D|];repeat (first [apply Nat.add_le_mono_l|apply Nat.add_le_mono_r|apply Nat.mul_le_mono_l]);apply Nat.eq_le_incl;exact T. }
 clear Count H D V;rename Ct into Count,Ht into H,VD into V,DD into D.
 pose proof (RadixScatter.private_sort_contents w b) as Contents;fold (RadixScatter.returned w b) in Contents.
 change (opt_contents(RadixScatter.returned w b)=map (RadixScatter.moving w)
   (sorted_values (@fst (list bool) (list bool)) w (seq_of(RadixSortedRead.rmap (coded key payload) t)))) in Contents.
 rewrite RadixSortedRead.mapped_contents,coded_sort,map_map in Contents;fold xs ys in Contents.
 destruct (RadixScatter.returned w b) as [r|] eqn:Out;[|cbn in Count;pose proof(RadixSortedRead.positive_leaves t);lia].
 cbn [opt_contents] in Contents;cbn [opt_leaves] in Count;cbn [opt_height] in H.
 assert (Wy:Forall (fun x=>length(key x)=w) ys) by (eapply Permutation_Forall;[apply sorted_permutation|exact W]).
 assert (Entries:seq_of r=map (fun x=>(@nil bool,key x++payload x)) ys).
 { rewrite Contents;apply map_ext_in;intros x I.
   unfold RadixScatter.moving,coded;cbn [fst snd];rewrite skipn_all2;[reflexivity|].
   apply Nat.eq_le_incl;exact(proj1(Forall_forall _ _) Wy x I). }
 assert (Empty:Forall (fun v=>fst v=[]) (seq_of r)).
 { rewrite Entries;apply Forall_forall;intros x P;apply in_map_iff in P as [? [<- _]];reflexivity. }
 set (u:=RadixDensePorts.decoded r);set (m:=Nat.iter w RadixAdjacent.pass u).
 assert (Sorted:seq_of u=map (saved key payload) ys).
 { unfold u,RadixDensePorts.decoded;rewrite RadixSortedRead.mapped_contents;etransitivity;[apply f_equal;exact Entries|];rewrite map_map;reflexivity. }
 destruct (RadixSortedRead.mapped_shape (fun v:RadixInteraction.cursor(list bool)=>(false,snd v)) r) as [Ku Tu].
 assert (Uc:RadixPartition.leaves u=RadixPartition.leaves t) by (etransitivity;[exact Ku|exact Count]).
 assert (Uh:RadixPartition.height u<=RadixPartition.height t+w) by (eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Tu|exact H]).
 destruct (RadixDensePorts.after_shape w u) as [Km Tm];fold m in Km,Tm;destruct (RadixDensePorts.rank_shape m) as [Kr Tr].

 set (cont:=node(Adj RadixAdjacentPorts.StartRank)[RadixInstalledRank.counter rank f;o]).
 destruct (@RadixInstalledKeys.run sym Adj pos rules (fun _=>eq_refl) RadixLevelHost.adjacent_table w u A cont) as [da [Mark BoundA]];fold m in Mark.
 set (seeded:=seed(RadixDensePorts.flags m)).
 destruct (@RadixInstalledRank.run sym rank pos rules (fun _=>eq_refl) rank_table f seeded A o) as [dr [Rank BoundR]].
 set (final:=Nat.iter f (@RadixRankBits.pass _) seeded);fold final in Rank.
 set (wc:=w*RadixAdjacentPorts.digit_cost(leaves u)+1);set (rc:=f*(2*(4*RadixRankPorts.leaves seeded-3)+3)+1).
 exists final,(d+(1+(da+(1+dr)))),(v+(1+(wc+(1+rc))));split.
 - unfold entry;fold b;eapply RAMPortTrace.link;[exact Go|].
   unfold RadixScatter.scatter_end;cbn [RadixPorts.bucket RadixPorts.root RadixPorts.get_tree option_map];rewrite (tree_sorted r Empty);fold u.
   eapply RAMPortTrace.link with(h:=RadixInstalledKeys.start Adj w u cont).
   + apply RAMPortTrace.one,firing;destruct u as [[flag bs]|l s];reflexivity.
   + eapply RAMPortTrace.link;[exact Mark|]. eapply RAMPortTrace.link;[|exact Rank].
     unfold RadixInstalledRank.start,RadixInstalledRank.value,seeded;rewrite tree_ready;destruct m as [[flag bs]|l s];apply RAMPortTrace.one,firing;reflexivity.
 - split.
   + eapply (@names_after_marking X key payload w f u ys Sorted Wy).
     pose proof (Permutation_length(sorted_permutation key w xs)) as Len;fold ys in Len;rewrite <-Len;unfold xs;rewrite seq_length;assumption.
   + unfold final;pose proof (@width_iter _ seeded 0 f (seed_width _))as Width;rewrite Nat.add_0_r in Width;split;[exact Width|].
     destruct (after_passes seeded f) as [L P];rewrite L,P;unfold seeded in *.
     split;[etransitivity;[exact Kr|];etransitivity;[exact Km|exact Uc]|].
     split;[eapply Nat.le_trans;[apply Nat.eq_le_incl;etransitivity;[exact Tr|exact Tm]|exact Uh]|].
     unfold wc,rc;rewrite Kr,Km,Uc;rewrite Tr,Tm in BoundR;split.
     * eapply RadixDensePorts.total_span;[exact Uh|exact D|exact BoundA|exact BoundR].
     * match goal with |- context [4*?k-3]=>replace k with (leaves t) by (symmetry;exact Uc) end.
       apply RadixDensePorts.total_work;[apply RadixSortedRead.positive_leaves|exact V].
Qed.
End Records.
Print Assumptions verified_rank.
