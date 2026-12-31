From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals.
From PTSrk.ExplicitPTS.research Require Import SparseViewNames RadixCatalog.
From PTSrk.ExplicitPTS.research Require RadixForestCatalog RadixBundleCatalog RadixVerdictCatalog RadixCatalogGeometry RadixClassGroups.
Import ListNotations.
Set Implicit Arguments.
(** A selected, padded operand always crosses a seam at its top level. Its
    unpadded part spells a nonempty normalized tree, and the marker makes
    the common power-of-two capacity strictly larger than that part. *)
Lemma split_alias v:forall cap bank,0<extent v<cap->alias(pad_view bank cap v)0 0 cap=None.
Proof. induction v as[|[s len] rest IH];intros cap bank Size;[change(0<0<cap)in Size;lia|].
 change(0<len+extent rest<cap)in Size;destruct len as[|len].
 - change(alias(pad_view bank cap rest)0 0 cap=None);apply IH;lia.
 - unfold pad_view;cbn[List.app alias];rewrite Nat.add_0_l;change((if cap<=?S len then Some(s+0)else None)=None).
   rewrite (proj2(Nat.leb_gt cap(S len))ltac:(lia));reflexivity. Qed.
Lemma real_size ts id t start v:nth_error(located 0 ts)id=Some(t,start)->
 let row:=RadixComparison.view_of v t start(operands_size ts) in 0<extent row<2^exponent ts.
Proof. intro I;pose proof(@catalog_normalized ts id t start v I)as N;apply(f_equal (@length nat))in N;
 rewrite materialize_length,length_map,prefix_length in N;pose proof(normalize_short v t);pose proof(@member_size t ts (@located_member ts 0 id t start I));
 pose proof(RadixCatalogGeometry.cap_covers(operands_size ts))as High;change(operands_size ts<2^exponent ts)in High;
 pose proof(RadixSliceForest.positive(AdaptiveMarker.normalize v t));cbn zeta;lia. Qed.
Lemma native_root ts id t start v i:
 nth_error(located 0 ts)id=Some(t,start)->nth_error(atlas_views ts)i=Some(RadixComparison.view_of v t start(operands_size ts))->
 resolve(catalog_bank ts)(padded_atlas ts)(2^exponent ts)(Window i 0)=Window i 0.
Proof. intros L V;set(row:=RadixComparison.view_of v t start(operands_size ts))in *.
 assert(G:get_view(padded_atlas ts)i=pad_view(catalog_bank ts)(2^exponent ts)row).
 { unfold get_view;eapply nth_error_nth;unfold padded_atlas;now rewrite nth_error_map,V. }
 unfold resolve;rewrite G;cbn[Nat.mul];rewrite split_alias by exact(@real_size ts id t start v L);reflexivity. Qed.
Lemma entry_window ts id t start v base i:
 nth_error(located 0 ts)id=Some(t,start)->nth_error(directory 0(located 0 ts))id=Some(base,group_roots(OccurrenceViews.roots t start))->
 i=base+chosen(AdaptiveMarker.embed v)(group_roots(OccurrenceViews.roots t start))->
 RadixVerdictCatalog.entry ts(id,v)=RadixVerdictRoots.Root(Window i 0)(extent(RadixComparison.view_of v t start(operands_size ts))).
Proof. intros Loc Dir Id;destruct(@directory_select(operands_size ts)(located 0 ts)0 id t start v Loc)as[z[Z[j[Off View]]]].
 rewrite Dir in Z;injection Z as <-;cbn[Nat.add]in Off;replace j with i in View by lia.
 change(nth_error(atlas_views ts)i=Some(RadixComparison.view_of v t start(operands_size ts)))in View.
 unfold RadixVerdictCatalog.entry,RadixVerdictCatalog.chosen_id;cbn[fst snd];rewrite Dir,<-Id;cbv zeta;rewrite (@native_root ts id t start v i Loc View).
 f_equal;f_equal;eapply nth_error_nth;exact View. Qed.
Definition group_key f rs(g:tree*list nat):=RadixClassGroups.name f rs(fst g).
Definition key_eq:=list_eq_dec Bool.bool_dec.
Fixpoint find_key(k:list bool)(xs:list(list bool)):option nat:=match xs with []=>None|h::tl=>if key_eq k h then Some 0 else option_map S(find_key k tl)end.
Definition offset k xs:=match find_key k xs with Some i=>S i|None=>0 end.
Lemma class_choice name key gs probe:(forall g,In g gs->(name(fst g)=probe <-> fst g=key))->
 offset probe(map(fun g:tree*list nat=>name(fst g))gs)=chosen key gs.
Proof. intro F;unfold offset,chosen;assert(A:find_key probe(map(fun g:tree*list nat=>name(fst g))gs)=slot key gs).
 { induction gs as[|[t ps]gs IH];[reflexivity|]. cbn[map find_key slot fst].
   pose proof(F(t,ps)(or_introl eq_refl))as R;cbn[fst]in R;destruct(key_eq probe(name t))as[Yes|No],(tree_eq key t)as[Same|Diff];
   [reflexivity|exfalso;apply Diff;symmetry;apply R;congruence|exfalso;apply No;symmetry;apply R;congruence|].
   f_equal;apply IH;intros g I;apply F;now right. }
 now rewrite A. Qed.
Lemma fields f rs t p pin:
 map fst(RadixForestRun.directory_contents f rs t p pin)=None::map(fun g=>Some(group_key f rs g))(group_roots(OccurrenceViews.roots t p)) /\
 map snd(RadixForestRun.directory_contents f rs t p pin)=map extent(bundle pin(t,p)).
Proof. unfold RadixForestRun.directory_contents,RadixBundleRun.lengths_,RadixBundleCatalog.located,bundle,descriptors;cbn[map fst snd];rewrite !map_map.
 split;f_equal;try reflexivity.
 - unfold RadixBundleRun.measure,RadixViewPieces.gaps;replace(p+size t-p)with(size t)by lia;reflexivity.
 - apply map_ext;intros[x ps];unfold RadixBundleRun.measure,RadixBundleCatalog.named;cbn[fst snd];rewrite RadixViewCatalog.pieces;reflexivity. Qed.
Print Assumptions entry_window.
Print Assumptions fields.
