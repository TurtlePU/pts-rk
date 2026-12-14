From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget RAMPlacement.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryFileRows.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryLookup RadixOrdinaryRecords RadixOrdinaryMaterialRun RadixOrdinaryDecideNative.
Import ListNotations.
Set Implicit Arguments.
Local Arguments at_site {ts p v} _.
Record reference:=Ref {address:nat;offset:nat;meaning:ClosedTarget.tree}.
Inductive expression:=At(a:reference)|Pi(a b:reference).
Definition value e:=match e with At a=>meaning a|Pi a b=>ClosedTarget.node prod_tag(meaning a)(meaning b)end.
Definition row w f rs a:=item w f rs(address a)(meaning a)(offset a).
Definition expr w f rs e:=match e with At a=>RadixOrdinaryExprRun.One(row w f rs a)|Pi a b=>RadixOrdinaryExprRun.Two(row w f rs a)(row w f rs b)end.
Definition located ts a:=In(AdaptiveMarker.embed(meaning a),offset a)(RadixSpanBank.sites 0 ts).
Definition locations ts e:=match e with At a=>located ts a|Pi a b=>located ts a /\located ts b end.
Definition present w f orig slots rs a:=RadixOrdinaryExprRun.present w f orig slots(row w f rs a).
Definition room f ts:=2*length(RadixInternBank.source ts)+2<2^f.
Lemma enough f ts:room f ts->cap f ts. Proof. unfold room,cap;lia. Qed.
Lemma subtree_mass f ts v p:safe f ts->cap f ts->In(v,p)(RadixSpanBank.sites 0 ts)->p+size v<=length(RadixInternBank.source ts).
Proof. intros Safe Cap At;pose proof(@RadixOrdinaryRecords.placed_bank f ts v p Safe ltac:(unfold cap in Cap;lia)At)as Places;pose proof(@located_size _ _ _ Places)as Bound;rewrite RadixOrdinaryRecords.tree_count,length_map in Bound;unfold RadixOrdinaryRecords.bank in Bound;now rewrite length_map,count in Bound. Qed.
Lemma data_fields w f rs ts a:safe f ts->room f ts->located ts a->
 length(RadixOrdinaryExprRun.extent(row w f rs a))=f /\number(RadixOrdinaryExprRun.extent(row w f rs a))=size(meaning a).
Proof. intros Safe Space At;apply measured;eapply row_bound;[exact Safe|apply enough,Space|exact At]. Qed.
Theorem expression_fields w f rs ts e:safe f ts->room f ts->locations ts e->
 let a:=expr w f rs e in let r:=RadixOrdinaryExprRun.material a in let rs0:=RadixOrdinaryRecords.bank f ts in
 RadixOrdinaryMaterialRun.describes f rs0 r(AdaptiveMarker.embed(value e)) /\RadixOrdinaryDecideNative.fit f r /\
 length(RadixOrdinaryExprRun.size_word a)=f /\number(RadixOrdinaryExprRun.size_word a)=size(value e).
Proof. intros Safe Space Links a r rs0;assert(Cap:cap f ts)by(apply enough,Space);destruct e as[h|h v].
 - destruct(@data_fields w f rs ts h Safe Space Links)as[H N];split;[unfold r,a,rs0;apply described;[exact Safe|exact Cap|apply at_site,Links]|split;[apply digits_length|auto]].
 - destruct Links as[L R];pose proof(@subtree_mass f ts _ _ Safe Cap L)as Ls;pose proof(@subtree_mass f ts _ _ Safe Cap R)as Rs;rewrite AdaptiveMarker.size_embed in Ls,Rs;
   destruct(@data_fields w f rs ts h Safe Space L)as[H N];destruct(@data_fields w f rs ts v Safe Space R)as[J M];
   pose proof(@described w f rs ts(address h)(meaning h)(offset h)Safe Cap(at_site L))as X;pose proof(@described w f rs ts(address v)(meaning v)(offset v)Safe Cap(at_site R))as Y;
   inversion X as[p x P PH| | ];inversion Y as[q y Q QH| | ];split;[apply RadixOrdinaryMaterialRun.ProductOf;first[exact PH|exact QH|apply digits_length]|];
   split;[split;apply digits_length|];change(length(RadixOrdinaryExprRun.sum_word(RadixOrdinaryExprRun.extent(row w f rs h))(RadixOrdinaryExprRun.extent(row w f rs v)))=f /\number(RadixOrdinaryExprRun.sum_word(RadixOrdinaryExprRun.extent(row w f rs h))(RadixOrdinaryExprRun.extent(row w f rs v)))=S(size(meaning h)+size(meaning v)));
   destruct(@RadixOrdinaryExprRun.plus_exact (RadixOrdinaryExprRun.extent(row w f rs h))(RadixOrdinaryExprRun.extent(row w f rs v))ltac:(lia)ltac:(rewrite H,N,M;unfold room in Space;lia))as[Width Val];split;lia. Qed.
Lemma full_ids w f m rs ts ids e:RadixInternKeys.valid f m rs->RadixOrdinaryLookup.faithful ts f rs ids->locations ts e->RadixOrdinaryDecideNative.id_fit f(expr w f rs e).
Proof. intros Good All;assert(One:forall a,located ts a->length(RadixOrdinaryExprRun.identity(row w f rs a))=f)by(intros a At;destruct(@RadixOrdinaryLookup.indexed f m rs ts ids(offset a)_ Good All(at_site At))as[_[_[_ H]]];exact H);destruct e;cbn [locations expr RadixOrdinaryDecideNative.id_fit];intuition. Qed.
Lemma known w f rs e:RadixOrdinaryExprRun.known_closed(expr w f rs e)=true->closed 0(value e).
Proof. destruct e as[a|a b];[apply live_closed|discriminate]. Qed.
Lemma semantic w f m rs ts ids a b:RadixInternKeys.valid f m rs->RadixOrdinaryLookup.faithful ts f rs ids->RadixOrdinaryLookup.exact_names ts ids->located ts a->located ts b->
 (RadixOrdinaryExprRun.identity(row w f rs a)=RadixOrdinaryExprRun.identity(row w f rs b)<->meaning a=meaning b).
Proof. intros Good All Exact A B;pose proof(@RadixOrdinaryLookup.indexed f m rs ts ids (offset a)_ Good All(at_site A))as[I W];pose proof(@RadixOrdinaryLookup.indexed f m rs ts ids (offset b)_ Good All(at_site B))as[J V];rewrite <-RadixOrdinaryLookup.unembed;exact(Exact _ _ _ _ _ _ _ _ (at_site A)(at_site B)I J). Qed.
Print Assumptions expression_fields.
