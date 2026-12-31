From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals NetBits NetALU NetVector.
From PTSrk.ExplicitPTS.research Require Import RadixOccurrenceGroups RadixPartition RadixSortedRead SparseSeams SparseViewNames AdaptiveMarker OccurrenceViews RadixCatalog RadixCatalogCost RadixPaddedGather
 RadixScatterNextAtlasStream RadixScatterNextInputs RadixScatterNextResolve RadixScatterNextMultiPiece RadixScatterNextAllPieces.
From PTSrk.ExplicitPTS.research Require RadixScatterNextShared RadixScatterNextAtlasPackets RadixScatterNextCatalogPlan RadixReadPorts RadixGatherPorts RadixPorts RadixScatterNextPieceProgram.
Import ListNotations.
Set Implicit Arguments.
Module V:=RadixScatterNextAtlasPackets. Module S:=RadixScatterNextShared. Module A:=S.A. Module R:=S.R. Module C:=A.C.
Lemma root_ends t:forall start cap,start+size t<=cap->Forall(fun x:tree*nat=>snd x+size(fst x)<=cap)(roots t start).
Proof. induction t;intros start cap Fit;cbn [roots];constructor;[exact Fit|constructor|exact Fit|constructor|exact Fit|constructor|exact Fit|].
 apply Forall_app;split;[apply IHt1|apply IHt2];cbn [size]in Fit;lia. Qed.
Definition group_ends cap g:=Forall(fun j=>j+size(fst g)<=cap)(snd g).
Lemma grouped_ends cap xs:Forall(fun x:tree*nat=>snd x+size(fst x)<=cap)xs->Forall(group_ends cap)(group_roots xs).
Proof. induction 1 as[|[k p]xs K H IH];[constructor|cbn [group_roots]];cbn [fst snd]in K;induction IH as[|[k' hits]gs Old Rest IR];cbn [insert_hit].
 - repeat constructor;exact K.
 - destruct(tree_eq k k')as[->|N];constructor;try assumption;unfold group_ends;cbn [fst snd];constructor;assumption. Qed.
Definition sources_le cap(v:view):=Forall(fun p:piece=>fst p<=cap)v.
Lemma pieces_sources cap width pin hits:Forall(fun i=>i+width<=cap)hits->pin<=cap->forall start lim,start<=cap->sources_le cap(OccurrenceViews.pieces pin width start lim hits).
Proof. intros H P;induction H;intros;cbn [OccurrenceViews.pieces];repeat constructor;try assumption;apply IHForall;assumption. Qed.
Lemma bundle_sources cap pin t i:pin<=cap->i+size t<=cap->Forall(sources_le cap)(bundle pin(t,i)).
Proof. intros Pin T;unfold bundle,descriptors;constructor;[repeat constructor;cbn;lia|];rewrite Forall_map.
 eapply Forall_impl;[|apply grouped_ends,root_ends,T];intros[k ps] F;apply pieces_sources;[exact F|assumption|lia]. Qed.
Lemma located_sources cap pin ts:pin<=cap->forall i,i+operands_size ts<=cap->Forall(sources_le cap)(concat(map(bundle pin)(located i ts))).
Proof. intro Fit;induction ts as[|t ts IH];intros i B;[constructor|];cbn[located map concat];apply Forall_app;split;[apply bundle_sources|apply IH];unfold operands_size,total in B|-*;cbn[map fold_right]in B;lia. Qed.
Theorem catalog_sources ts q:operands_size ts<=q->Forall(fun v=>Forall(fun p:piece=>fst p<2^field_for_words q)v)(padded_atlas ts).
Proof. intro B;pose proof(RadixScatterNextCatalogPlan.capacity q)as Z;pose proof(@located_sources (operands_size ts)(operands_size ts)ts ltac:(lia)0 ltac:(lia))as H.
 unfold padded_atlas;rewrite Forall_map;eapply Forall_impl;[|exact H];intros v Fit;unfold pad_view;apply Forall_app;split.
 - eapply Forall_impl;[|exact Fit];intros p P;change(fst p<=operands_size ts)in P;change(fst p<2^field_for_words q);nia.
 - constructor;[cbn[fst];rewrite data_length;nia|constructor]. Qed.
Lemma tagged_windows k get n:forall i,
 map(fun x=>R.site(V.window x))(V.tagged_groups i(map(C.windows k)(map get(seq i n))))=
 flat_map(fun id=>map(Window id)(crossing_blocks 0(widths(get id))(2^k)))(seq i n).
Proof. induction n;intros;[reflexivity|]. cbn[seq map V.tagged_groups flat_map];rewrite map_app,map_map,IHn;f_equal;rewrite <-C.catalog_windows,map_map;apply map_ext;intros[en b];reflexivity. Qed.
Theorem catalog_parents ts j:map R.site(V.ps(S j)(length(catalog_bank ts))(padded_atlas ts))=parents ts j.
Proof. unfold V.ps,parents,sites;rewrite map_app,!map_map;f_equal.
 set(vs:=padded_atlas ts). rewrite <-(RadixReadPorts.from_indices vs []) at 1. rewrite tagged_windows,Nat.pow_succ_r';reflexivity. Qed.
Lemma catalog_height ts j:V.height j(length(catalog_bank ts))(padded_atlas ts)=home_width ts j.
Proof. unfold V.height,A.F.home_width,home_width;rewrite <-V.parent_count,<-catalog_parents,length_map;reflexivity. Qed.
Lemma donor_rows f c vs:forall i,map(fun x=>seg_write f c(fst x)(snd x))(V.tagged_groups i(map C.donors vs))=segs f c i vs.
Proof. induction vs;intros;[reflexivity|];cbn [V.tagged_groups map segs];rewrite map_app,map_map,IHvs;reflexivity. Qed.
Lemma catalog_donors f c vs:0<f->map(fun x=>seg_write f c(fst x)(snd x))(V.ds f vs)=segs f c 0(all_views f vs).
Proof. intro F;unfold V.ds,all_views,origin;cbn [segs map];rewrite donor_rows;assert(H:1<2^f)by(apply Nat.pow_gt_1;lia);destruct(2^f-1)as[|n]eqn:E;[lia|];reflexivity. Qed.
Lemma donor_members f vs:0<f->limit f(all_views f vs)->Forall(fun x=>fst x<2^f /\ lower(snd x)<2^f /\ upper(snd x)<2^f)(V.ds f vs).
Proof. intros F L;constructor;[cbn;pose proof(Nat.pow_nonzero 2 f ltac:(lia));lia|];apply Forall_forall;intros[g d]M;destruct(V.group_member _ _ _ _ M)as[n[row[At[I E]]]];rewrite nth_error_map in At.
 destruct(nth_error vs n)as[v|]eqn:Vv;try discriminate;inversion At;subst row;apply(@source_fits f(all_views f vs)g v d L);[subst g;exact Vv|exact E]. Qed.
Definition children f k(a:R.position):=[R.loc f k a false;R.loc f k a true].
Lemma catalogue_children f ts j:
 flat_map(children f(S j))(V.ps(S j)(length(catalog_bank ts))(padded_atlas ts))=map(locate(2^j))(RadixScatterNextCatalogPlan.nominations ts j).
Proof. unfold RadixScatterNextCatalogPlan.nominations,RadixScatterNextCatalogPlan.kids,RadixScatterNextPieceProgram.paired;rewrite <-catalog_parents.
 generalize(V.ps(S j)(length(catalog_bank ts))(padded_atlas ts));intros xs;induction xs;[reflexivity|]. cbn[flat_map map children List.app];rewrite IHxs;unfold R.loc,R.site;now rewrite !R.E.points. Qed.
Definition private f:=RadixGatherPorts.private(keywidth f)(group_cmp f)(tag_field(keywidth f))(column_value f).
Lemma probes_count f k h i xs:length(@R.probes unit k f h i xs)=2*length xs.
Proof. revert i;induction xs;intro;cbn[R.probes length];[lia|rewrite IHxs;lia]. Qed.
Lemma programs_count f k c xs:length(@R.programs unit k f c xs)=2*length xs.
Proof. unfold R.programs;induction xs;cbn [flat_map List.app length];lia. Qed.
Print Assumptions catalog_sources.
Print Assumptions catalog_parents.
Print Assumptions catalogue_children.
Lemma left_programs {X:Set} k f c xs:
 @R.programs X k f c xs=map(R.program f c(2^(k-1)))(flat_map(children f k)xs).
Proof. unfold R.programs;induction xs;[reflexivity|];cbn[map children flat_map List.app];now rewrite IHxs. Qed.
Lemma right_probes {X:Set} f k h xs:Forall(fun x=>group x<2^f /\ offset x<2^f)(flat_map(children f k)xs)->forall i,
 @R.probes X k f h i xs=map(fun x=>R.single(private f x))(probes f(S h)(2*i)(flat_map(children f k)xs)).
Proof. induction xs;intros Fit i;[reflexivity|];cbn [children flat_map List.app]in Fit|-*;inversion Fit as[|l ls [G O] F];inversion F as[|r rs [G2 O2] FF].
 cbn[R.probes probes map];rewrite (IHxs FF);unfold R.pkt;rewrite !R.E.Q.private_probe by assumption;replace(2*S i)with(S(S(2*i)))by lia;reflexivity. Qed.
Lemma left_donors {X:Set} f c vs:0<f->c<2^f->limit f(all_views f vs)->
 map(@R.src_packet X f c)(V.ds f vs)=map(fun x=>R.single(private f x))(segs f c 0(all_views f vs)).
Proof. intros F C L;rewrite <-catalog_donors by assumption;rewrite map_map;apply map_ext_in;intros [g d] I;destruct(proj1(Forall_forall _ _)(donor_members F L) _ I)as[G [Lo Hi]];unfold R.src_packet,private;rewrite R.D.private_donor by assumption;reflexivity. Qed.
Definition level_parents ts j:=V.ps(S j)(length(catalog_bank ts))(padded_atlas ts).
Lemma point_fits ts q j:operands_size ts<=q->j<=RadixCatalog.exponent ts->
 let f:=field_for_words q in Forall(fun x=>group x<2^f /\ offset x<2^f)(flat_map(children f(S j))(level_parents ts j)).
Proof. intros B J f;unfold level_parents;rewrite catalogue_children,Forall_map.
 destruct(@RadixScatterNextCatalogPlan.atlas_fields q ts B)as[Cap[V _]];change(S(length(padded_atlas ts))<=2^f)in V;
 eapply Forall_impl;[|exact(@RadixScatterNextCatalogPlan.child_fields q ts j B J)];intros[a|id b]G;unfold valid_site,position in G;cbn [locate group offset] in G|-*;fold f in G;lia. Qed.
Theorem remote_packets {X:Set} ts q j h:operands_size ts<=q->j<=RadixCatalog.exponent ts->
 let f:=field_for_words q in let vs:=padded_atlas ts in let cap:=length(catalog_bank ts) in let ps:=level_parents ts j in
 map(@R.src_packet X f cap)(V.ds f vs)++@R.probes X(S j)f h 0 ps =
 map(fun x=>R.single(private f x))(RadixScatterNextAllPieces.source f(S h)(catalog_bank ts)vs(2^j)(RadixScatterNextCatalogPlan.nominations ts j)).
Proof. intros Q J f vs cap ps;destruct(@RadixScatterNextCatalogPlan.atlas_fields q ts Q)as[Cap Lim];unfold RadixScatterNextAllPieces.source,rows;rewrite map_app;f_equal.
 - apply left_donors;[unfold f,field_for_words;lia|exact Cap|exact Lim].
 - rewrite right_probes by(apply point_fits;assumption);unfold ps,level_parents;rewrite catalogue_children;reflexivity. Qed.
Theorem remote_programs {X:Set} ts q j:
 let f:=field_for_words q in let cap:=length(catalog_bank ts) in let ps:=level_parents ts j in
 @R.programs X(S j)f cap ps=map(fun s=>R.script(template f cap(2^j)s))(RadixScatterNextCatalogPlan.nominations ts j).
Proof. intros f cap ps;rewrite left_programs;unfold ps,level_parents;rewrite catalogue_children,map_map;replace(S j-1)with j by lia;reflexivity. Qed.
Lemma destinations ts q j:
 let f:=field_for_words q in let ps:=level_parents ts j in
 map(fun a=>RadixLevelGather.bits f(R.site a))ps=map(RadixLevelGather.bits f)(parents ts j).
Proof. intros f ps;unfold ps,level_parents;rewrite <-map_map,catalog_parents;reflexivity. Qed.
Lemma full_pack {X}h(xs:list X):length xs<=2^h->pack_rows(S h)xs=pack_rows h xs.
Proof. intro Fit;rewrite pack_split,firstn_all2,skipn_all2,pack_empty by assumption;destruct(pack_rows h xs);reflexivity. Qed.
Lemma extra_pack {X}h d(xs:list X):length xs<=2^h->pack_rows(d+h)xs=pack_rows h xs.
Proof. intro F;induction d;[reflexivity|];cbn[Nat.add];rewrite full_pack;[exact IHd|eapply Nat.le_trans;[exact F|apply Nat.pow_le_mono_r;lia]]. Qed.
Lemma same_pack {X}h k(xs:list X):length xs<=2^h->length xs<=2^k->pack_rows h xs=pack_rows k xs.
Proof. intros H K;destruct(Nat.leb_spec h k);[replace k with(k-h+h)by lia;symmetry;apply extra_pack,H|replace h with(h-k+k)by lia;apply extra_pack,K]. Qed.
Print Assumptions remote_packets.
Print Assumptions remote_programs.
