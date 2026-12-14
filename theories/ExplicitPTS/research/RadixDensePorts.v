From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection NetAdd.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixLevel RadixRankBits RadixAdjacent
 RadixReplyTraversal RadixAdjacentPorts RadixDenseRows.
From PTSrk.ExplicitPTS.research Require RadixInstalledRank RadixOpenPorts RadixPorts RadixScatter RadixRankPorts RadixSortedRead.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma sort_polar s : positive(sort_label s)=RadixPorts.positive s.
Proof. destruct s;reflexivity. Qed.
Lemma sort_rows s n : table(sort_label s)(sort_label n)=option_map(place sort_label)(RadixPorts.table s n).
Proof. destruct s,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma rank_rows s n : table(R s)(R n)=option_map(place R)(RadixRankPorts.table s n).
Proof. destruct s;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma shared_bits bs : RadixOpenPorts.lit R (RadixRankPorts.bits bs)=bytes bs.
Proof. induction bs;cbn;congruence. Qed.
Definition flags (t:rope RadixAdjacent.row):=RadixSortedRead.rmap swap_flag t.
Lemma rank_input t : RadixOpenPorts.lit R (RadixRankPorts.tree (seed(flags t)))=base t.
Proof. induction t as [[b bs]|l L r R'];cbn [flags RadixSortedRead.rmap swap_flag fst snd seed RadixRankPorts.tree RadixOpenPorts.lit base map];rewrite ?shared_bits;cbn [bytes];try reflexivity;unfold flags in *;congruence. Qed.
Lemma sort_bits (A:Set) bs : rename sort_label (@RadixPorts.bits A bs)=material(bytes bs).
Proof. induction bs;cbn;congruence. Qed.
Definition decoded (t:rope(RadixInteraction.cursor (list bool))) :=
 RadixSortedRead.rmap (fun v=>(false,snd v)) t.
Lemma sort_tree (A:Set) t : Forall (fun p=>fst p=[]) (seq_of t) ->
 rename sort_label (@RadixPorts.tree A t)=material(base(decoded t)).
Proof.
 induction t as [[k x]|l L r R'];intros C.
 - inversion C as [|? ? Clear _];cbn [fst] in Clear;subst k.
   cbn [RadixPorts.tree decoded RadixSortedRead.rmap base snd rename map material bytes sort_label].
   now rewrite !sort_bits.
 - cbn [seq_of] in C;apply Forall_app in C as [Cl Cr];cbn [RadixPorts.tree RadixPorts.fork_term decoded RadixSortedRead.rmap base rename map material sort_label].
   now rewrite L,R' by assumption.
Qed.
Lemma after_shape w t :
 RadixPartition.leaves(Nat.iter w RadixAdjacent.pass t)=RadixPartition.leaves t /\
 RadixPartition.height(Nat.iter w RadixAdjacent.pass t)=RadixPartition.height t.
Proof. induction w;[split;reflexivity|]. rewrite Nat.iter_succ;destruct (step_shape (Nat.iter w RadixAdjacent.pass t)) as [X Y];now rewrite X,Y. Qed.
Lemma rank_shape t : RadixRankPorts.leaves(seed(flags t))=RadixPartition.leaves t /\
 RadixRankPorts.height(seed(flags t))=RadixPartition.height t.
Proof. unfold flags;induction t as [[d bs]|l [X Y] r [Z W]];cbn;[split;reflexivity|split;congruence]. Qed.

Definition next_rank {A:Set} f (o:term symbol A):=node StartRank[material(bytes(repeat false f));o].
Definition next_keys {A:Set} w f (o:term symbol A):=node StartKeys[material(bytes(repeat false w));next_rank f o].
Lemma call_keys {A:Set} t w f (o:term symbol A):
 RAMPortTrace.path positive table (equation(material(base t))(next_keys w f o)) 1 1 (input w t (next_rank f o)).
Proof. destruct t as [[b x]|l r];apply RAMPortTrace.one,firing;reflexivity. Qed.
Lemma call_rank {A:Set} t f (o:term symbol A):
 RAMPortTrace.path positive table (output t (next_rank f o)) 1 1 (RadixInstalledRank.start R f (seed(flags t)) o).
Proof. unfold RadixInstalledRank.start,RadixInstalledRank.value,RadixInstalledRank.counter;rewrite shared_bits,rank_input.
 destruct t as [[b x]|l r];apply RAMPortTrace.one,firing;reflexivity. Qed.
Lemma total_span w f ht hs d a r :
 hs<=ht+w -> d<=1+w*(3*(ht+w)+4) -> a<=1+w*(6*hs+6) -> r<=1+f*(6*hs+5) ->
 d+(1+(a+(1+r)))<=6+(w+f+1)*(10*(ht+w)+13).
Proof.
 intros H D A R;assert (Hw:w*hs<=w*(ht+w)) by (apply Nat.mul_le_mono_l;lia).
 assert (Hf:f*hs<=f*(ht+w)) by (apply Nat.mul_le_mono_l;lia).
 nia.
Qed.
Lemma total_work w f k v : 0<k -> v<=1+w*(5*k+3) ->
 v+(1+((w*digit_cost k+1)+(1+(f*(2*(4*k-3)+3)+1))))<=6+(w+f)*(16*k+4).
Proof.
 intros K V;unfold digit_cost. replace (5*k-3+(4*k-3)+3) with (9*k-3) by lia.
 assert (A:w*(9*k-3)<=w*(9*k)) by (apply Nat.mul_le_mono_l;lia).
 assert (B:f*(2*(4*k-3)+3)<=f*(8*k)) by (apply Nat.mul_le_mono_l;lia).
 nia.
Qed.
Section Records.
Context {X:Set}(key payload:X->list bool).
Definition start {A:Set} w f t (o:term symbol A):=RadixScatter.scatter_start sort_label w
 (Some(RadixSortedRead.rmap (coded key payload) t)) (next_keys w f o).
Definition ranked {A:Set} t (o:term symbol A):=equation(RadixInstalledRank.value R t)o.

(** The two counters and the attached site field are all present at entry.
    The sort, equality test at every boundary, and exclusive prefix scan
    are successive interactions on a single output continuation. *)
Theorem verified_rank {A:Set} w f t (o:term symbol A):
 Forall (fun x=>length(key x)=w) (seq_of t) -> RadixPartition.leaves t<=2^f ->
 exists final d c, RAMPortTrace.path positive table (start w f t o) d c (ranked final o) /\
   RadixRankBits.result final = map (strip payload) (label_rows (RadixOrder.value key) (sorted_values key w (seq_of t)) 0) /\
   d<=6+(w+f+1)*(10*(RadixPartition.height t+w)+13) /\
   c<=6+(w+f)*(16*RadixPartition.leaves t+4).
Proof.
 intros W Fit;set (xs:=seq_of t);set (ys:=sorted_values key w xs).
 set (b:=Some(RadixSortedRead.rmap (coded key payload) t)).
 destruct (@RadixScatter.scatter_run symbol sort_label positive table sort_polar sort_rows A w b (next_keys w f o)) as [d [v [Go [D V]]]].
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
 set (u:=decoded r);set (m:=Nat.iter w RadixAdjacent.pass u).
 assert (Sorted:seq_of u=map (saved key payload) ys).
 { unfold u,decoded;rewrite RadixSortedRead.mapped_contents;etransitivity;[apply f_equal;exact Entries|];rewrite map_map;reflexivity. }
 destruct (RadixSortedRead.mapped_shape (fun v:RadixInteraction.cursor(list bool)=>(false,snd v)) r) as [Ku Tu].
 assert (Uc:RadixPartition.leaves u=RadixPartition.leaves t) by (etransitivity;[exact Ku|exact Count]).
 assert (Uh:RadixPartition.height u<=RadixPartition.height t+w) by (eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Tu|exact H]).
 destruct (after_shape w u) as [Km Tm];fold m in Km,Tm;destruct (rank_shape m) as [Kr Tr].
 destruct (key_execution w u (next_rank f o)) as [da [Mark BoundA]];fold m in Mark.
 destruct (@RadixInstalledRank.run symbol R positive table (fun _=>eq_refl) rank_rows f (seed(flags m)) A o)
   as [dr [Rank BoundR]].
 eexists;exists (d+(1+(da+(1+dr)))),(v+(1+((w*digit_cost(RadixPartition.leaves u)+1)+(1+(f*(2*(4*RadixRankPorts.leaves(seed(flags m))-3)+3)+1)))));split.
 - unfold start;fold b;eapply RAMPortTrace.link;[exact Go|].
   unfold RadixScatter.scatter_end;cbn [RadixPorts.bucket RadixPorts.root RadixPorts.get_tree option_map];rewrite (sort_tree A r Empty);fold u.
   eapply RAMPortTrace.link;[apply call_keys|]. eapply RAMPortTrace.link;[exact Mark|].
   eapply RAMPortTrace.link;[apply call_rank|exact Rank].
 - split.
   + eapply (@names_after_marking X key payload w f u ys Sorted Wy).
     pose proof (Permutation_length (sorted_permutation key w xs)) as Len;fold ys in Len;rewrite <-Len;unfold xs;rewrite seq_length;assumption.
   + rewrite Kr,Km,Uc;rewrite Tr,Tm in BoundR;split.
     * eapply total_span;[exact Uh|exact D|exact BoundA|exact BoundR].
     * match goal with |- context [4*?k-3]=>replace k with (RadixPartition.leaves t) by (symmetry;exact Uc) end.
       apply total_work;[apply RadixSortedRead.positive_leaves|exact V].
Qed.
End Records.
Print Assumptions verified_rank.
