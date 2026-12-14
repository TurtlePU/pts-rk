From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget CompactScope CompactRecords RAMPortGraph RecordRequests RAMPlacement PRAMBorrow.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOrdinaryDirectory.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryNames RadixOrdinaryCompare RadixOrdinaryBudget RadixOrdinaryForest RadixOrdinarySites RadixArgumentSites RadixArgumentLayout RadixPositionFlow RadixPositionTable RadixSpanBank RadixInternBank RadixClassGroups AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive operand xs lib x :nat->ClosedTarget.tree->Prop:=
 |Raw p t:p<RadixOrdinaryForest.count x->placed xs p(raw_node t)->operand xs lib x p t
 |Erased p c:In(p,c)(RadixArgumentLayout.records lib 0)->operand xs lib x p(RecordRequests.erase c).
Definition trees:=RadixOrdinaryNames.trees.
Lemma roots_at ts k u:nth_error(flat_map RadixInternBank.roots ts)k=Some u->nth_error(RadixSpanBank.sites 0 ts)k=Some(u,k).
Proof. rewrite <-(@RadixSpanBank.site_roots ts 0),nth_error_map;destruct(nth_error (RadixSpanBank.sites 0 ts) k)as[[t j]|]eqn:X;try discriminate;intros E;injection E as <-;
 pose proof(RadixPositionTable.forest_positions ts 0)as T;apply(f_equal(fun l=>nth_error l k))in T;rewrite nth_error_map,X in T;cbn [option_map snd]in T;
 assert(B:k<length(RadixDepthForest.text ts))by(rewrite <-RadixPositionTable.token_count;apply nth_error_Some;congruence);
 rewrite nth_error_seq,(proj2(Nat.ltb_lt _ _)B)in T;cbn[Nat.add]in T;now injection T as ->. Qed.
Lemma roots_map es:flat_map RadixInternBank.roots(map RadixArgumentLayout.term es)=flat_map(fun e=>RadixInternBank.roots(RadixArgumentLayout.term e))es.
Proof. induction es;cbn;congruence. Qed.
Lemma roots_length es:length(flat_map(fun e=>RadixInternBank.roots(RadixArgumentLayout.term e))es)=RadixArgumentLayout.total es.
Proof. induction es;[reflexivity|cbn[flat_map];rewrite length_app,RadixArgumentSites.nroot,IHes;reflexivity]. Qed.
Lemma raw_site xs lib x p t:logical x=library_node lib->placed xs 0(logical x)->p<RadixOrdinaryForest.count x->placed xs p(raw_node t)->exists j,
 In(p,j)(cover_rows x lib)/\nth_error(RadixSpanBank.sites 0(trees lib x))j=Some(AdaptiveMarker.embed t,j).
Proof. intros Eq File Range At;destruct(@RadixOrdinarySites.cover x 0 p ltac:(lia))as[y Y];
 assert(Raw:logical y=raw_node t)by(exact(@RadixOrdinarySites.raw_identical t xs p(logical y)At(RadixOrdinarySites.below_placed Y File)(RadixOrdinarySites.below_shape Y(eq_rect_r RAMLayout.shape(proj2(RAMFileLayout.file_form lib))Eq))));
 destruct(RadixArgumentSites.owned_root(RadixOrdinaryForest.owner Y)(offset lib))as[k[In0 Sub]];exists(offset lib+k);split;[unfold cover_rows;now rewrite <-in_rev|apply roots_at];
 unfold trees,RadixOrdinaryNames.trees;rewrite forest,roots_map,flat_map_app;rewrite nth_error_app2,roots_length by(rewrite roots_length;unfold offset;lia);
 replace(offset lib+k-RadixArgumentLayout.total(args lib))with k by(unfold offset;lia);cbn[flat_map];rewrite app_nil_r,Sub;f_equal;apply RadixOrdinaryForest.ordinary,Raw. Qed.
Lemma erased_site lib x p c:RadixArgumentLayout.legal_file lib->In(p,c)(RadixArgumentLayout.records lib 0)->exists j,
 In(p,j)(RadixJointInput.positions lib)/\nth_error(RadixSpanBank.sites 0(trees lib x))j=Some(AdaptiveMarker.embed(RecordRequests.erase c),j).
Proof. intros Scope At;destruct(RadixArgumentSites.owned_forest(@RadixArgumentLayout.in_file lib 0 p c [] At)0)as[k[Map Root]];exists k;split;[unfold RadixJointInput.positions,RadixJointInput.args;now rewrite <-in_rev|apply roots_at];unfold trees,RadixOrdinaryNames.trees;
 rewrite forest,roots_map,flat_map_app,nth_error_app1 by(apply nth_error_Some;unfold args;congruence);unfold args;rewrite Root;f_equal;apply RadixArgumentLayout.erased;exact(@RadixArgumentLayout.indexed_file lib(Scope)0 p c At). Qed.
Definition sized_at f rs t j:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed t,j).
Theorem resolve xs w lib x rs p t:let f:=S(S w)in let ts:=trees lib x in logical x=library_node lib->placed xs 0(logical x)->RadixArgumentLayout.legal_file lib->2*RadixOrdinaryForest.count x<=2^w->operand xs lib x p t->exists j,
 nth_error(RadixSpanBank.sites 0 ts)j=Some(AdaptiveMarker.embed t,j)/\RadixOrdinaryCompare.present(database w x lib)(RadixPositionTable.position_db f rs ts)(digits w p)(sized_at f rs t j).
Proof. intros f ts Eq File Scope Fit O;
 assert(Count:length(RadixDepthForest.text ts)<2^w)by(change(length(RadixInternBank.source(RadixOrdinaryNames.trees lib x))<2^w);rewrite RadixOrdinaryNames.spelled,RadixArgumentLayout.text_length;pose proof(@RadixOrdinaryBudget.capacity lib x Eq);lia).
 assert(Sites:length(RadixDepthForest.text ts)<2^f)by(unfold f;cbn[Nat.pow];lia).
 assert(Info:exists j,nth_error(RadixSpanBank.sites 0 ts)j=Some(AdaptiveMarker.embed t,j)/\RadixRAMTrie.read(digits w p)(database w x lib)=Some(RadixPositionTable.raw_value w(p,j))).
 { destruct O as[p t Bound Raw|p c In0].
   - destruct(@raw_site xs lib x p t Eq File Bound Raw)as[j [At S]];exists j;split;[exact S|eapply ordinary_lookup;[exact Eq|exact(eq_rect _ (fun tree=>placed xs 0 tree)File _ Eq)|exact Raw|lia|exact Bound|exact At]].
   - destruct(@erased_site lib x p c Scope In0)as[j [At S]];exists j;split;[exact S|];apply(@proof_lookup w x lib(p,j));[unfold RadixArgumentLayout.lib_size;rewrite <-Eq;change(RadixOrdinaryForest.count x<=2^w);lia|exact At]. }
 destruct Info as[j[Found Lookup]];assert(L:j<2^w)by(assert(j<length(RadixSpanBank.sites 0 ts))by(apply nth_error_Some;congruence);rewrite RadixPositionTable.token_count in H;lia).
 exists j;split;[exact Found|];unfold RadixOrdinaryCompare.present;split;[rewrite digits_length;apply keeps,RadixRAMTrie.empty|];split;[change(RadixRAMTrie.fits(length(digits f j))(RadixPositionTable.position_db f rs ts));rewrite digits_length;apply RadixPositionTable.fill_keeps;[apply RadixPositionTable.site_width|constructor]|];split.
 - unfold RadixPositionTable.raw_value,RadixPositionTable.raw_pos in Lookup;cbn[snd]in Lookup;now rewrite RadixPositionTable.numeric_pad in Lookup by exact L.
 - apply(@RadixPositionTable.lookup (RadixPositionTable.rows f rs ts) f RadixRAMTrie.Empty (sized_at f rs t j)(RadixPositionTable.site_width f rs ts)(@RadixPositionTable.sites_distinct f rs ts Sites)(RadixRAMTrie.empty f)).
   unfold RadixPositionTable.rows,sized_at;apply in_map_iff;exists(AdaptiveMarker.embed t,j);split;[reflexivity|eapply nth_error_In;exact Found]. Qed.
Definition exact_names ts (ids:list(list bool)):=forall i j t p u s a b,nth_error(RadixSpanBank.sites 0 ts)i=Some(t,p)->nth_error(RadixSpanBank.sites 0 ts)j=Some(u,s)->nth_error ids i=Some a->nth_error ids j=Some b->(a=b<->t=u).
Definition faithful ts f rs ids:=Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids.
Lemma indexed f m rs ts ids p t:RadixInternKeys.valid f m rs->faithful ts f rs ids->nth_error(RadixSpanBank.sites 0 ts)p=Some(t,p)->
 nth_error ids p=Some(RadixPositionTable.name(RadixPositionTable.at_pos f rs(t,p))) /\RadixPositionScan.full f(RadixPositionTable.at_pos f rs(t,p)).
Proof. intros Good All At;destruct(@RadixPositionFlow.aligned f m rs ts ids Good All)as[Ei[_[_ Width]]];rewrite Ei;unfold RadixPositionTable.rows in *;rewrite nth_error_map,nth_error_map,At;split;[reflexivity|];apply(proj1(Forall_forall _ _)Width);apply in_map;eapply nth_error_In;exact At. Qed.
Lemma bool_eq xs ys:RadixOrdinaryCompare.agree xs ys=true<->xs=ys.
Proof. unfold RadixOrdinaryCompare.agree;destruct(list_eq_dec Bool.bool_dec xs ys);intuition congruence. Qed.
Lemma unembed s t:AdaptiveMarker.embed s=AdaptiveMarker.embed t<->s=t.
Proof. split;[intro E;apply(f_equal(AdaptiveMarker.fill t))in E;now rewrite !AdaptiveMarker.fill_embed in E|now intros ->]. Qed.
Theorem ordinary_read {U:Set} (xs:list Framing.record) w lib x m rs ids p q s t(o:term RadixOrdinaryCompare.label U):let f:=S(S w)in let ts:=trees lib x in let src:=database w x lib in let dst:=RadixPositionTable.position_db f rs ts in
 logical x=library_node lib->placed xs 0(logical x)->RadixArgumentLayout.legal_file lib->2*RadixOrdinaryForest.count x<=2^w->operand xs lib x p s->operand xs lib x q t->RadixInternKeys.valid f m rs->faithful ts f rs ids->exact_names ts ids->exists a b d,
 let l:=sized_at f rs s a in let r:=sized_at f rs t b in let result:=RadixOrdinaryCompare.agree(RadixPositionTable.name l)(RadixPositionTable.name r)in
 RadixBackendWire.path RadixOrdinaryCompare.pos RadixOrdinaryCompare.table(RadixOrdinaryCompare.input(digits w p)(digits w q)src dst o)d d(RadixOrdinaryCompare.answer src dst l r o) /\
 (result=true <->s=t) /\(forall k,closed 0 t->(result=true<->lift k 0 s=t)) /\ d<=6*w+24*f+45.
Proof. intros f ts src dst Eq File Scope Cap Source Target Good All Exact;
 destruct(@resolve xs w lib x rs p s Eq File Scope Cap Source)as[a[A Front]];destruct(@resolve xs w lib x rs q t Eq File Scope Cap Target)as[b[B Back]];fold ts in A,B;fold src dst f in Front,Back;
 pose proof(@indexed f m rs ts ids a _ Good All A)as[I W];pose proof(@indexed f m rs ts ids b _ Good All B)as[J V];destruct(@RadixOrdinaryCompare.compare_sites U w f src dst(digits w p)(digits w q)(sized_at f rs s a)(sized_at f rs t b)o Front Back(digits_length _ _)(digits_length _ _)W V)as[d[Run Cost]];
 exists a,b,d;cbv zeta;split;[exact Run|];pose proof(Exact _ _ _ _ _ _ _ _ A B I J)as E;assert(M:RadixOrdinaryCompare.agree(RadixPositionTable.name(sized_at f rs s a))(RadixPositionTable.name(sized_at f rs t b))=true<->s=t)by(rewrite bool_eq;unfold sized_at;rewrite E;apply unembed);split;[exact M|];split;[intros k Closed;rewrite M;apply iff_sym,PRAMBorrow.weakening_at_closed_target,Closed|exact Cost]. Qed.
Print Assumptions ordinary_read.
