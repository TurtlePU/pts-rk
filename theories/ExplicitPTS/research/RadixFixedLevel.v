From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Sorting.Sorted Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetBits GroupMachine CompactRecords RecordCodec.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOccurrenceGroups RadixOrder RadixGroups SparseViewNames RadixLevel
  RadixLevelGather RadixCatalogCost RadixCatalog RadixOperands.
Import ListNotations.
Set Implicit Arguments.

Definition ordered f (rs:list row) := sorted_values (key_field f) (2*f) rs.
Definition labelled f rs := label_rows (value (key_field f)) (ordered f rs) 0.
Definition fits f (rs:list row) := Forall (fun r=>fits_pair (2^f) (snd r)) rs.

Lemma positional w a b c d : b<2^w -> d<2^w ->
 (b+2^w*a <= d+2^w*c <-> a<c \/ (a=c /\ b<=d)).
Proof.
  intros B D;destruct (Nat.lt_trichotomy a c) as [L|[E|G]].
  - assert (H: 2^w*(S a)<=2^w*c) by (apply Nat.mul_le_mono_l;lia).
    rewrite Nat.mul_succ_r in H;lia.
  - subst;lia.
  - assert (H: 2^w*(S c)<=2^w*a) by (apply Nat.mul_le_mono_l;lia).
    rewrite Nat.mul_succ_r in H;lia.
Qed.
Lemma packed_order f (a b:row):
  fits_pair (2^f) (snd a) -> fits_pair (2^f) (snd b) ->
  (value (key_field f) a <= value (key_field f) b <->
   fst(snd a)<fst(snd b) \/ (fst(snd a)=fst(snd b) /\ snd(snd a)<=snd(snd b))).
Proof.
  intros [L R] [L' R'];change (value (pair_word f) (snd a)<=value (pair_word f) (snd b) <-> fst(snd a)<fst(snd b) \/ (fst(snd a)=fst(snd b) /\ snd(snd a)<=snd(snd b))).
  rewrite !pair_word_value by assumption. now apply positional.
Qed.
Lemma fits_at f rs : fits f rs -> forall a,In a rs -> fits_pair (2^f) (snd a).
Proof. intros H a A;exact (proj1(Forall_forall _ _) H a A). Qed.
Lemma compare_keys f g rs a b : fits f rs -> fits g rs -> In a rs -> In b rs ->
  (value (key_field f) a<=value (key_field f) b <->value (key_field g) a<=value (key_field g) b).
Proof. intros F G A B;rewrite !packed_order by (eapply fits_at;eassumption);reflexivity. Qed.
Lemma same_key f g rs a b : fits f rs -> fits g rs -> In a rs -> In b rs ->
  (value (key_field f) a =? value (key_field f) b) =
  (value (key_field g) a =? value (key_field g) b).
Proof.
  intros F G A B;apply eq_true_iff_eq;rewrite !Nat.eqb_eq.
  pose proof (@compare_keys f g rs a b F G A B);
  pose proof (@compare_keys f g rs b a F G B A);lia.
Qed.

Lemma transfer_order {A}(f g:A->nat) xs :
  (forall a b,In a xs->In b xs->f a<=f b->g a<=g b)->
  StronglySorted Nat.le (map f xs)->StronglySorted Nat.le (map g xs).
Proof.
  induction xs as [|x xs IH];intros Map S;[constructor|]. inversion S as [|? ? T F];subst.
  cbn [map];constructor.
  - apply IH;[intros a b Ma Mb L;apply Map;[now right|now right|exact L]|exact T].
  - apply Forall_forall;intros y Y;apply in_map_iff in Y as [z [<- Z]].
    apply Map;[now left|now right|];eapply (proj1 (Forall_forall _ _) F);now apply in_map.
Qed.
Lemma stable_rows {A} (k:A->nat) xs : forall ys,
  map k xs=map k ys ->
  (forall a,In a xs -> filter (fun x=>k x =? k a) xs=filter(fun x=>k x =? k a) ys) -> xs=ys.
Proof.
  induction xs as [|x xs IH];intros [|y ys] K Same;try discriminate;[reflexivity|].
  cbn [map] in K;injection K as E K. pose proof (Same x (or_introl eq_refl)) as Heads.
  cbn [filter] in Heads;rewrite <-E,Nat.eqb_refl in Heads;injection Heads as <- _.
  f_equal;apply IH;[exact K|]. intros a M;specialize (Same a (or_intror M)).
  cbn [filter] in Same;destruct (k x =? k a);congruence.
Qed.
Theorem same_sorted_rows f g rs : fits f rs -> fits g rs -> ordered f rs=ordered g rs.
Proof.
  intros F G;pose proof (sorted_permutation (key_field f) (2*f) rs) as Pf;
  pose proof (sorted_permutation (key_field g) (2*g) rs) as Pg;fold (ordered f rs) in Pf;fold (ordered g rs) in Pg.
  assert (Len:forall w r,length(key_field w r)<=2*w)
    by (intros;unfold key_field,pair_word;rewrite length_app,!digits_length;lia).
  pose proof (@sorted_valued row (key_field f) _ rs (Len f)) as Of;
  pose proof (@sorted_valued row (key_field g) _ rs (Len g)) as Og.
  apply (stable_rows (value(key_field f))).
  - apply GroupMachine.sorted_permutation;[exact Of| |apply Permutation_map;eapply Permutation_trans;[apply Permutation_sym,Pf|exact Pg]].
    eapply transfer_order;[|exact Og];intros a b A B L.
    assert (Ar:In a rs) by (eapply Permutation_in;[apply Permutation_sym,Pg|exact A]).
    assert (Br:In b rs) by (eapply Permutation_in;[apply Permutation_sym,Pg|exact B]).
    exact (proj1 (@compare_keys g f rs a b G F Ar Br) L).
  - intros a A;assert (Here:In a rs) by (eapply Permutation_in;[apply Permutation_sym,Pf|exact A]).
    unfold ordered at 1;rewrite sorted_stable.
    transitivity (filter (fun x=>value(key_field g)x =? value(key_field g)a) rs).
    + apply filter_ext_in;intros x X;apply (@same_key f g rs x a F G X Here).
    + rewrite <- (sorted_stable (key_field g) (2*g) rs (value(key_field g)a)).
      apply filter_ext_in;intros x X;symmetry;eapply (@same_key f g rs x a);try assumption.
      eapply Permutation_in;[apply Permutation_sym,Pg|exact X].
Qed.
Lemma labels_unchanged {A}(f g:A->nat) xs :
  (forall a b,In a xs->In b xs->(f a=?f b)=(g a=?g b)) ->
  forall n,label_rows f xs n=label_rows g xs n.
Proof.
  induction xs as [|x xs IH];intros E n;[reflexivity|].
  cbn [label_rows];f_equal. unfold next_rank;rewrite E by
    (first [now left|destruct xs as [|y ys];[now left|right;now left]]).
  apply IH;intros a b Ma Mb;apply E;now right.
Qed.
Theorem same_ranked_rows f g rs : fits f rs -> fits g rs -> labelled f rs=labelled g rs.
Proof.
  intros F G;unfold labelled;rewrite (@same_sorted_rows f g rs F G).
  apply labels_unchanged;intros a b A B;eapply (@same_key f g rs a b F G).
  all:eapply Permutation_in;[apply Permutation_sym,sorted_permutation|eassumption].
Qed.
Lemma minimal_fits rs : fits (field_width (map snd rs)) rs.
Proof.
  apply Forall_forall;intros r M;apply field_fits,in_map;exact M.
Qed.
Theorem fixed_level f ss pair : fits f (input_rows ss pair) ->
  map strip (labelled f (input_rows ss pair))=label_level ss pair.
Proof. intro F;unfold label_level;f_equal;apply same_ranked_rows;auto using minimal_fits. Qed.

Definition required (rs:list row) := field_width (map snd rs).
Lemma fits_widen f g rs : f<=g -> fits f rs -> fits g rs.
Proof.
  intros LE F;eapply Forall_impl;[|exact F]. intros x [B C];unfold fits_pair;split.
  all:eapply Nat.lt_le_trans;[eassumption|apply Nat.pow_le_mono_r;lia].
Qed.
Lemma required_le f rs : fits f rs -> required rs<=f.
Proof.
  intro F;unfold required,field_width;apply Nat.log2_up_le_pow2;[lia|].
  assert (P:0<2^f) by (pose proof (Nat.pow_nonzero 2 f ltac:(lia));lia).
  induction rs as [|r rs IH];[cbn;lia|]. inversion F as [|? ? [A B] Rest];subst.
  specialize (IH Rest);unfold pair_max in *;cbn [map fold_right];lia.
Qed.
(** The executable sorter consumes attached bit cursors on the same
    pruned ropes as the port machine. Comparing adjacent half names
    directly avoids materializing a padded concatenation as a unary nat. *)
Definition cursor_rows f (rs:list row) := cursor_sort (key_field f) (2*f) rs.
Lemma cursor_rows_exact f rs : cursor_rows f rs=ordered f rs.
Proof. apply cursor_sort_exact. Qed.

Definition equal_halves (a b:row) :=
  (fst(snd a)=?fst(snd b)) && (snd(snd a)=?snd(snd b)).
Lemma equal_halves_exact f a b : fits_pair (2^f) (snd a) -> fits_pair (2^f) (snd b) ->
  equal_halves a b=(value(key_field f)a =? value(key_field f)b).
Proof.
  intros A B;unfold equal_halves;apply eq_true_iff_eq.
  rewrite andb_true_iff,!Nat.eqb_eq;pose proof (@packed_order f a b A B);
  pose proof (@packed_order f b a B A);lia.
Qed.
Fixpoint rank_halves (rs:list row) (rank:nat) :=
  match rs with []=>[] | x::xs=>(x,rank)::rank_halves xs
    (if equal_halves x (hd x xs) then rank else S rank) end.
Lemma rank_halves_exact f rs : fits f rs ->
  forall rank,rank_halves rs rank=label_rows (value(key_field f)) rs rank.
Proof.
  intro F;induction F as [|x xs X Rest IH];intro r;[reflexivity|].
  cbn [rank_halves label_rows];rewrite IH;unfold next_rank.
  f_equal;f_equal;apply (f_equal (fun b:bool=>if b then r else S r)).
  apply equal_halves_exact;[exact X|].
  destruct xs as [|y ys];[exact X|inversion Rest;assumption].
Qed.
Definition rank_cursors f rs:=rank_halves (cursor_rows f rs) 0.
Theorem rank_cursors_exact f rs : fits f rs -> rank_cursors f rs=labelled f rs.
Proof.
  intro F;unfold rank_cursors,labelled;rewrite cursor_rows_exact.
  apply rank_halves_exact;eapply Permutation_Forall;[apply sorted_permutation|exact F].
Qed.

Definition fixed_step f data vs w old ss :=
  let rs:=attach_children ss (gather old (destinations data vs w ss)) in
  map strip (rank_cursors (Nat.max f (required rs)) rs).
Lemma fixed_step_exact f data vs w old ss : fixed_step f data vs w old ss=step data vs w old ss.
Proof.
  unfold fixed_step,step,label_attached;set (rs:=attach_children _ _);f_equal.
  assert (F:fits (Nat.max f (required rs)) rs) by
    (eapply fits_widen;[apply Nat.le_max_r|apply minimal_fits]).
  rewrite rank_cursors_exact by exact F;apply same_ranked_rows;[exact F|apply minimal_fits].
Qed.
Fixpoint fixed_gathered_levels f data pad vs j : table :=
  match j with
  | 0=>build data pad vs radix_pair_rank 0
  | S k=>let w:=2^k in fixed_step f data vs w (fixed_gathered_levels f data pad vs k) (sites data vs (2*w))
  end.
Theorem fixed_gathered_levels_exact f data pad vs j :
  fixed_gathered_levels f data pad vs j=gathered_levels data pad vs j.
Proof. induction j;[reflexivity|];cbn [fixed_gathered_levels gathered_levels];rewrite IHj;apply fixed_step_exact. Qed.

Definition gathered_rows ts j :=
 let data:=catalog_bank ts in let vs:=padded_atlas ts in let w:=2^j in
 let ss:=local_sites ts (S j) in let old:=gathered_levels data 0 vs j in
 attach_children ss (gather old (destinations data vs w ss)).
Lemma gathered_rows_exact ts j : gathered_rows ts j=input_rows (local_sites ts (S j)) (half_pair ts j).
Proof.
  unfold gathered_rows;rewrite attach_exact;unfold input_rows,half_pair,old_names.
  apply map_ext;intro s;f_equal;unfold successors,SparseViewNames.read;now rewrite !gathered_reads.
Qed.
Lemma gathered_pairs ts j : map snd (gathered_rows ts j)=actual_pairs ts j.
Proof. now rewrite gathered_rows_exact,row_pairs. Qed.
Lemma serial_fits_gathered f ts j:
 Forall (fits_pair (2^f)) (actual_pairs ts j) -> fits f (gathered_rows ts j).
Proof. rewrite <-gathered_pairs,Forall_map;auto. Qed.

(** For an aligned serial input, the fixed field used in the physical
    sort budgets suffices at every level, including the first token level. *)
Theorem serial_fixed_level ws file multiplier :
 RecordCodec.aligned ws=true -> parse (RecordCodec.records ws)=Some file -> 0<multiplier ->
 let q:=length ws in let ts:=file_operands file in let f:=field_bits multiplier q in
 Forall (fun n=>n<2^(multiplier*NetBits.exponent q)) ws ->
 forall j, let rs:=gathered_rows ts j in
 Nat.max f (required rs)=f /\
 ordered f rs=ordered (required rs) rs /\
 labelled f rs=labelled (required rs) rs /\
 map strip (labelled f rs)=gathered_levels (catalog_bank ts) 0 (padded_atlas ts) (S j).
Proof.
 intros Aligned P M q ts f W j rs.
 pose proof (@serial_catalog_sort_work ws file multiplier unit tt Aligned P M W) as [Bounds _].
 assert (F:fits f rs) by (apply serial_fits_gathered,Bounds).
 split;[apply Nat.max_l,required_le,F|];split;[exact (@same_sorted_rows f (required rs) rs F (minimal_fits rs))|].
 split;[exact (@same_ranked_rows f (required rs) rs F (minimal_fits rs))|].
 rewrite (@same_ranked_rows f (required rs) rs F (minimal_fits rs));reflexivity.
Qed.
Print Assumptions same_sorted_rows.
Print Assumptions same_ranked_rows.
Print Assumptions rank_cursors_exact.
Print Assumptions fixed_gathered_levels_exact.
Print Assumptions serial_fixed_level.
