From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMNames.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker OccurrenceViews SparseViewNames
  RadixComparison RadixGroups RadixLevel RadixLevelGather.
Import ListNotations.
Set Implicit Arguments.

(** Group occurrences in preorder. The exact subtree key here is represented
    by its tree, so marker-containing keys can be kept as ordinary unused
    groups. Queries always use the disjoint embedding of a literal argument. *)
Definition groups := list (tree * list nat).
Fixpoint insert_hit (x:tree) (p:nat) (gs:groups) : groups :=
  match gs with
  | [] => [(x,[p])]
  | (y,ps)::ys => if tree_eq x y then (y,p::ps)::ys else (y,ps)::insert_hit x p ys
  end.
Fixpoint group_roots (rows:list (tree*nat)) : groups :=
  match rows with [] => [] | (x,p)::ys => insert_hit x p (group_roots ys) end.
Fixpoint hits (x:tree) (gs:groups) :=
  match gs with [] => [] | (y,ps)::ys => if tree_eq x y then ps else hits x ys end.

Lemma inserted_hits x y p gs :
  hits x (insert_hit y p gs) = if tree_eq x y then p::hits x gs else hits x gs.
Proof.
  induction gs as [|[k ps] ks IH];cbn [hits insert_hit].
  - destruct (tree_eq x y);reflexivity.
  - destruct (tree_eq y k) as [->|N];cbn [hits].
    + destruct (tree_eq x k);reflexivity.
    + destruct (tree_eq x k) as [->|D];[destruct (tree_eq k y);congruence|exact IH].
Qed.
Lemma group_hits v rows : hits (embed v) (group_roots rows) = matches v rows.
Proof.
  induction rows as [|[y p] ys IH];[reflexivity|].
  cbn [group_roots];rewrite inserted_hits,IH.
  unfold matches;cbn [filter fst];unfold compare_tree;destruct (tree_eq y (embed v)),
    (tree_eq (embed v) y);cbn;congruence.
Qed.

Definition total {A} (f:A->nat) (xs:list A) := fold_right Nat.add 0 (map f xs).
Lemma total_app {A} (f:A->nat) xs ys : total f (xs++ys)=total f xs + total f ys.
Proof. unfold total;induction xs;cbn;lia. Qed.
Definition mass (gs:groups) := total (fun g=>length (snd g)) gs.
Lemma insert_mass x p gs : mass (insert_hit x p gs)=S(mass gs).
Proof. induction gs as [|[y ps] ys IH];[reflexivity|].
  unfold mass,total in *;cbn [insert_hit];destruct (tree_eq x y);cbn;lia.
Qed.
Lemma insert_count x p gs : length(insert_hit x p gs)<= S(length gs).
Proof. induction gs as [|[y ps] ys IH];[reflexivity|].
  cbn [insert_hit];destruct (tree_eq x y);cbn [length];lia.
Qed.
Lemma groups_size rows : mass (group_roots rows)=length rows /\ length(group_roots rows)<=length rows.
Proof. induction rows as [|[y p] ys [M N]];[split;reflexivity|].
  cbn [group_roots length];rewrite insert_mass;pose proof (insert_count y p (group_roots ys));lia.
Qed.

Definition descriptors (pos len pin:nat) (gs:groups) : list view :=
  [(pos,len)] :: map (fun '(x,ps)=>pieces pin (size x) pos (pos+len) ps) gs.

Fixpoint slot (key:tree) (gs:groups) : option nat :=
  match gs with [] => None | (k,ps)::rest =>
    if tree_eq key k then Some 0 else option_map S (slot key rest) end.
Definition chosen key gs := match slot key gs with Some i => S i | None => 0 end.

Lemma slot_some key gs : forall i, slot key gs=Some i ->
  nth_error gs i=Some(key,hits key gs).
Proof.
  induction gs as [|[x ps] gs IH];intros i E;cbn [slot] in E;[discriminate|].
  destruct (tree_eq key x) as [->|N];cbn [hits].
  - destruct (tree_eq x x);[injection E as <-;reflexivity|contradiction].
  - destruct (tree_eq key x);[contradiction|].
    destruct (slot key gs) as [k|] eqn:K;cbn in E;[injection E as <-|discriminate].
    apply IH;reflexivity.
Qed.
Lemma slot_none key gs : slot key gs=None -> hits key gs=[].
Proof. induction gs as [|[x ps] gs IH];[reflexivity|].
  cbn [slot hits];destruct (tree_eq key x);[discriminate|].
  destruct (slot key gs);cbn;[discriminate|auto].
Qed.

Definition bundle pin (entry:tree*nat) :=
  let '(t,pos):=entry in descriptors pos (size t) pin (group_roots (roots t pos)).

Lemma chosen_view pin t pos v :
 nth_error (bundle pin (t,pos)) (chosen (embed v) (group_roots (roots t pos))) =
 Some (view_of v t pos pin).
Proof.
  unfold bundle,chosen,view_of,descriptors.
  remember (group_roots (roots t pos)) as gs;rewrite <-group_hits,<-Heqgs.
  destruct (slot (embed v) gs) as [i|] eqn:E.
  - cbn [nth_error];rewrite nth_error_map,(slot_some _ _ E);cbn;now rewrite size_embed.
  - rewrite (slot_none _ _ E);cbn [pieces nth_error]. f_equal;f_equal;f_equal;lia.
Qed.

Lemma descriptors_count pos len pin gs :
 total (@length piece) (descriptors pos len pin gs)=1+2*mass gs+length gs.
Proof.
  unfold descriptors;cbn [total map fold_right length snd].
  induction gs as [|[x ps] gs IH];[reflexivity|].
  unfold mass,total in *;cbn in *;rewrite pieces_count;lia.
Qed.

Definition operands_size (ts:list tree) := total size ts.
Fixpoint located (pos:nat) (ts:list tree) : list (tree*nat) :=
  match ts with []=>[] | t::rest=>(t,pos)::located (pos+size t) rest end.
Definition catalog_text (ts:list tree) := flat_map prefix ts ++ prefix marker.
Definition catalog_bank ts := map token_word (catalog_text ts).
Definition bundles ts := map (bundle (operands_size ts)) (located 0 ts).
Definition atlas_views ts := concat (bundles ts).
Definition exponent ts := Nat.log2_up (S (operands_size ts)).
Definition padded_atlas ts :=
  map (pad_view (catalog_bank ts) (2^exponent ts)) (atlas_views ts).

Lemma flat_prefix_length ts : length(flat_map prefix ts)=operands_size ts.
Proof. unfold operands_size,total;induction ts;[reflexivity|]. cbn.
  rewrite length_app,prefix_length;lia.
Qed.

Lemma padded_bundles_budget pin b w ts : forall start,
  total (@length piece) (map (pad_view b w)
    (concat(map (bundle pin) (located start ts)))) <= 6*operands_size ts.
Proof.
  induction ts as [|t ts IH];intro start;[reflexivity|].
  change (total (@length piece)
           (map (pad_view b w)
              (bundle pin (t,start) ++ concat (map (bundle pin) (located (start+size t) ts))))
          <= 6*(size t+operands_size ts)).
  rewrite map_app,total_app. specialize (IH (start+size t)).
  assert (Pad: forall vs, total (@length piece) (map (pad_view b w) vs)=
                           total (@length piece) vs + length vs).
  { induction vs as [|v vs IV];[reflexivity|].
    unfold total in *;cbn;unfold pad_view at 1;rewrite length_app;cbn;lia. }
  rewrite Pad. unfold bundle. rewrite descriptors_count.
  cbn [descriptors length];rewrite length_map.
  destruct (groups_size (roots t start)) as [M N]; rewrite roots_count in M,N.
  assert (0<size t) by (destruct t;cbn;lia). unfold bundle in IH;lia.
Qed.

Lemma atlas_piece_budget ts :
  SparseViewNames.piece_count (padded_atlas ts) <= 6 * operands_size ts.
Proof. apply padded_bundles_budget. Qed.

(** Compute one naming table for the entire catalog. A query consults only
    the operand's key directory and a stored (length,root) record. *)
Fixpoint directory (start:nat) (es:list (tree*nat)) : list (nat*groups) :=
  match es with
  | [] => []
  | (t,pos)::rest =>
     let gs:=group_roots (roots t pos) in
     (start,gs)::directory (start+S(length gs)) rest
  end.

Fixpoint attach (f:nat->nat) (start:nat) (vs:list view) : list (nat*nat) :=
  match vs with [] => [] | v::rest => (extent v,f start)::attach f (S start) rest end.
Definition prepared := (list (nat*groups) * list (nat*nat))%type.
Definition finish_catalog (ts:list tree) (rows:table) : prepared :=
  let bank:=catalog_bank ts in
  let j:=exponent ts in let width:=2^j in
  let raw:=atlas_views ts in let vs:=map (pad_view bank width) raw in
  let named:=attach (fun i=>read bank vs width rows (Window i 0)) 0 raw in
  (directory 0 (located 0 ts),named).
Definition prepare (ts:list tree) : prepared :=
  finish_catalog ts (RadixLevelGather.gathered_levels
    (catalog_bank ts) 0 (padded_atlas ts) (exponent ts)).
Definition query (cache:prepared) (id:nat) (v:tree) :=
  match nth_error (fst cache) id with
  | None=> None
  | Some (base,gs) => nth_error (snd cache) (base+chosen (embed v) gs)
  end.

Lemma attach_at f vs : forall start i v, nth_error vs i=Some v ->
  nth_error (attach f start vs) i=Some (extent v,f (start+i)).
Proof.
  induction vs as [|a vs IH];intros start [|i] v E;try discriminate.
  - injection E as <-;cbn [attach nth_error];now rewrite Nat.add_0_r.
  - cbn [attach nth_error] in *;replace (start+S i) with (S start+i) by lia;now apply IH.
Qed.

Lemma directory_select pin es : forall start id t pos v,
  nth_error es id = Some(t,pos) ->
  exists base, nth_error (directory start es) id = Some (base,group_roots (roots t pos)) /\
   exists i, start+i=base+chosen (embed v) (group_roots (roots t pos)) /\
     nth_error (concat(map (bundle pin) es)) i = Some(view_of v t pos pin).
Proof.
  induction es as [|[u here] es IH];intros start [|id] t pos v E;try discriminate.
  - injection E as <- <-;exists start;split;[reflexivity|].
    eexists;split;[reflexivity|]. cbn [map concat].
    pose proof (chosen_view pin u here v) as V.
    rewrite nth_error_app1;[exact V|apply nth_error_Some;congruence].
  - cbn [nth_error] in E.
    destruct (IH (start+S(length (group_roots (roots u here)))) id t pos v E)
      as [base [Dir [i [Off V]]]].
    exists base;split;[exact Dir|].
    exists (length(bundle pin (u,here))+i);split.
    + unfold bundle,descriptors;cbn [length];rewrite length_map;lia.
    + cbn [map concat];rewrite nth_error_app2 by lia.
      replace (length(bundle pin (u,here))+i-length(bundle pin (u,here))) with i by lia;exact V.
Qed.

Lemma query_at ts id t pos v :
 nth_error (located 0 ts) id=Some(t,pos) ->
 exists i, nth_error (atlas_views ts) i=Some(view_of v t pos (operands_size ts)) /\
   query (prepare ts) id v=Some (extent(view_of v t pos (operands_size ts)),
     root_name (catalog_bank ts) 0 (padded_atlas ts) radix_pair_rank (exponent ts) i).
Proof.
  intro E;destruct (@directory_select (operands_size ts) (located 0 ts) 0 id t pos v E)
    as [base [D [i [Off V]]]].
  exists i;split;[exact V|]. unfold query,prepare,finish_catalog;cbn [fst snd];rewrite D,<-Off;cbn [Nat.add].
  rewrite (@attach_at _ _ 0 i _ V). unfold root_name,read,padded_atlas.
  now rewrite RadixLevelGather.gathered_reads.
Qed.

Lemma located_prefix ts : forall bank tail base id t pos,
 skipn base bank=flat_map prefix ts++tail -> nth_error(located base ts) id=Some(t,pos) ->
 exists suffix, skipn pos bank=prefix t++suffix.
Proof.
  induction ts as [|u ts IH];intros bank tail base [|id] t pos B I;try discriminate.
  - injection I as <- <-;rewrite B;cbn [flat_map];rewrite <-app_assoc;eauto.
  - cbn [located nth_error] in I;eapply IH;[|exact I].
    replace (base+size u) with (size u+base) by lia;rewrite <-skipn_skipn,B.
    cbn [flat_map];rewrite <-app_assoc,<-prefix_length,skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.

Lemma catalog_normalized ts id t pos v : nth_error(located 0 ts) id=Some(t,pos) ->
  materialize (catalog_bank ts) 0 (view_of v t pos (operands_size ts)) =
   map token_word (prefix (normalize v t)).
Proof.
  intro E. destruct (@located_prefix ts (catalog_text ts) (prefix marker) 0 id t pos eq_refl E)
    as [tail T].
  unfold catalog_bank; eapply normalized_view;[| |exact T|].
  - pose proof (f_equal (@length Intervals.token) T) as H;rewrite length_skipn,length_app,prefix_length in H.
    assert (0<size t) by (destruct t;cbn;lia);lia.
  - unfold catalog_text;rewrite length_app,flat_prefix_length;cbn [marker prefix length];lia.
  - unfold catalog_text,read_piece;cbn [fst snd];rewrite <-flat_prefix_length,skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.

Lemma normalize_short v t : size(normalize v t)<=size t.
Proof.
  assert (W: forall u, size(wrap v u)<=size u).
  { intros u;unfold wrap;destruct (tree_eq u (embed v));[destruct u;cbn;lia|lia]. }
  induction t;cbn [normalize];eapply Nat.le_trans;try apply W;cbn [size];lia.
Qed.
Lemma located_member ts base id t pos : nth_error (located base ts) id=Some(t,pos) -> In t ts.
Proof. revert base id;induction ts as [|u ts IH];intros base [|id] E;try discriminate.
  - injection E as <- <-;now left.
  - right; eapply IH;exact E.
Qed.
Lemma member_size t ts : In t ts -> size t<=operands_size ts.
Proof. unfold operands_size,total;induction ts as [|u ts IH];[contradiction|];intros [<-|M];
  cbn in *;intuition lia.
Qed.
Lemma catalog_fits ts id t pos v : nth_error (located 0 ts) id=Some(t,pos) ->
  extent(view_of v t pos (operands_size ts))<=2^exponent ts.
Proof.
  intro E;pose proof (@catalog_normalized ts id t pos v E) as V;apply (f_equal (@length nat)) in V.
  rewrite materialize_length,length_map,prefix_length in V.
  pose proof (normalize_short v t);pose proof (@member_size t ts (@located_member ts 0 id t pos E)).
  assert (S(operands_size ts)<=2^exponent ts) by (unfold exponent;apply Nat.log2_up_le_pow2;lia).
  lia.
Qed.

Lemma same_atlas_roots ts i k l r :
 nth_error (atlas_views ts) i=Some l -> nth_error (atlas_views ts) k=Some r ->
 extent l<=2^exponent ts -> extent r<=2^exponent ts ->
 ((extent l,root_name (catalog_bank ts) 0 (padded_atlas ts) radix_pair_rank (exponent ts) i) =
  (extent r,root_name (catalog_bank ts) 0 (padded_atlas ts) radix_pair_rank (exponent ts) k) <->
  materialize (catalog_bank ts) 0 l=materialize (catalog_bank ts) 0 r).
Proof.
  intros L R W Y.
  assert (V: forall a ps, nth_error (atlas_views ts) a=Some ps ->
    get_view (padded_atlas ts) a=pad_view (catalog_bank ts) (2^exponent ts) ps).
  { intros a ps H;unfold get_view; eapply nth_error_nth;unfold padded_atlas;now rewrite nth_error_map,H. }
  assert (B: forall a ps, nth_error (atlas_views ts) a=Some ps -> a<length(padded_atlas ts)).
  { intros a ps H;unfold padded_atlas;rewrite length_map;apply nth_error_Some;congruence. }
  pose proof (V _ _ L) as VL;pose proof (V _ _ R) as VR.
  assert (WL: extent(get_view (padded_atlas ts) i)=2^exponent ts) by (rewrite VL;now apply padded_extent).
  assert (WR: extent(get_view (padded_atlas ts) k)=2^exponent ts) by (rewrite VR;now apply padded_extent).
  assert (P: forall a b c d:nat, (a,b)=(c,d) <-> a=c /\ b=d).
  { intros;split;[intros H;injection H;auto|intros [-> ->];reflexivity]. }
  rewrite P,radix_sparse_roots_exact by (try eapply B;eauto;lia).
  rewrite !full_view_string by congruence;rewrite VL,VR,!padded_contents.
  split.
  - intros [Len Eq];rewrite Len in Eq;now apply app_inv_tail in Eq.
  - intro Eq;assert (Len:extent l=extent r) by (rewrite <- (@materialize_length (catalog_bank ts) 0 l),
      <- (@materialize_length (catalog_bank ts) 0 r);now rewrite Eq).
    split;[exact Len|now rewrite Eq,Len].
Qed.

Theorem shared_query_exact ts id jd s t p q v z :
 nth_error (located 0 ts) id=Some(s,p) -> nth_error (located 0 ts) jd=Some(t,q) ->
 (query (prepare ts) id v=query (prepare ts) jd z <-> normalize v s=normalize z t).
Proof.
  intros S T;destruct (@query_at ts id s p v S) as [i [I A]],
    (@query_at ts jd t q z T) as [k [K B]].
  rewrite A,B. assert (O:forall m n:nat*nat, Some m=Some n <-> m=n) by (split;congruence).
  rewrite O,(@same_atlas_roots ts i k _ _ I K (@catalog_fits ts id s p v S)
    (@catalog_fits ts jd t q z T)),(@catalog_normalized ts id s p v S),
    (@catalog_normalized ts jd t q z T).
  split;[apply word_prefix_inj|congruence].
Qed.

Theorem atlas_level_budget ts j :
  length(sites (catalog_bank ts) (padded_atlas ts) (2^j)) <= 2+7*operands_size ts.
Proof.
  pose proof (@sparse_row_bound (catalog_bank ts) (padded_atlas ts) j) as N.
  pose proof (atlas_piece_budget ts) as P. unfold catalog_bank, catalog_text in N.
  rewrite length_map,length_app,flat_prefix_length in N;cbn [length marker prefix] in N.
  eapply Nat.le_trans;[exact N|lia].
Qed.

Lemma locate_input ts : forall pos id t, nth_error ts id=Some t ->
  exists start,nth_error (located pos ts) id=Some(t,start).
Proof.
  induction ts as [|u ts IH];intros pos [|id] t H;try discriminate.
  - injection H as <-;exists pos;reflexivity.
  - cbn [located nth_error];apply IH;exact H.
Qed.
Definition equal_queries (cache:prepared) (id jd:nat) (v z:tree) :=
  match query cache id v, query cache jd z with
  | Some (a,b), Some (c,d) => (a =? c) && (b =? d)
  | _,_ => false
  end.
Theorem equal_queries_exact ts id jd s t v z :
 nth_error ts id=Some s -> nth_error ts jd=Some t ->
 (equal_queries (prepare ts) id jd v z=true <-> normalize v s=normalize z t).
Proof.
  intros L R;destruct (@locate_input ts 0 id s L) as [p S],
                      (@locate_input ts 0 jd t R) as [q T].
  rewrite <-(@shared_query_exact ts id jd s t p q v z S T).
  destruct (@query_at ts id s p v S) as [i [I A]],(@query_at ts jd t q z T) as [k [K B]].
  unfold equal_queries;rewrite A,B,andb_true_iff,!Nat.eqb_eq;split.
  - intros [-> ->];reflexivity.
  - intros E;injection E;auto.
Qed.

Definition catalog_application (cache:prepared) body_id target_id b (T v:tree) :=
  match first 0 b with
  | None=> equal_queries cache body_id target_id (rank 0) (rank 0)
  | Some _=> if closed_dec 0 v then equal_queries cache body_id target_id v v else false
  end.
Theorem catalog_application_exact ts body_id target_id b T v :
  nth_error ts body_id=Some(mark 0 b) -> nth_error ts target_id=Some(embed T) ->
  closed 0 T ->
  (catalog_application (prepare ts) body_id target_id b T v=true <-> substitute 0 v b=T).
Proof.
  intros B D C;unfold catalog_application;destruct (first 0 b) as [p|] eqn:F.
  - destruct (closed_dec 0 v) as [V|O].
    + rewrite (@equal_queries_exact ts body_id target_id _ _ v v B D);now apply closed_argument_views.
    + split;[discriminate|intro E].
      destruct (first_occurrence b T p F C v E) as [V _];contradiction.
  - rewrite (@equal_queries_exact ts body_id target_id _ _ (rank 0) (rank 0) B D),
      closed_argument_views by constructor.
    rewrite (absent_independent b 0 v (rank 0) F);reflexivity.
Qed.

Print Assumptions atlas_piece_budget.
Print Assumptions shared_query_exact.
Print Assumptions atlas_level_budget.
Print Assumptions catalog_application_exact.
