From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetALU.
From PTSrk.ExplicitPTS.research Require RadixArgumentSites RadixRAMTrie RadixDepthForest RadixAddressed RadixClassGroups RadixSpanBank RadixInternBank RadixInternKeys OccurrenceViews.
Import ListNotations.
Set Implicit Arguments.
Module T:=RadixRAMTrie. Module F:=RadixDepthForest. Module B:=RadixSpanBank. Module C:=RadixClassGroups.
Definition tag b:=T.R.Small b false false false false false false.
Definition entry:=((list bool * list bool) * (list bool * bool))%type.
Definition start(z:entry):=fst(fst z).
Definition finish(z:entry):=snd(fst z).
Definition name(z:entry):=fst(snd z).
Definition closed0(z:entry):=snd(snd z).
Definition value(z:entry):T.I.entry:=(tag(closed0 z),name z,finish z).
Definition at_pos f rs(z:ClosedTarget.tree*nat):entry:=(B.interval_at f z,(C.name f rs(fst z),RadixArgumentSites.flag(fst z))).
Fixpoint fill (xs:list entry)t:=match xs with []=>t|x::ys=>fill ys(T.write(start x)(value x)t)end.
Definition keys:=map start.
Lemma fill_keeps xs:forall h t,Forall(fun x=>length(start x)=h)xs->T.fits h t->T.fits h(fill xs t).
Proof. induction xs;intros h t Sizes Fits;[exact Fits|];inversion Sizes as[|? ? F G];subst;apply IHxs;auto;apply T.update_shape,Fits. Qed.
Lemma untouched xs:forall h t k,Forall(fun x=>length(start x)=h)xs->T.fits h t->length k=h->~In k(keys xs)->T.read k(fill xs t)=T.read k t.
Proof. induction xs as[|x xs IH];intros h t k Width Fits K Not;[reflexivity|].
 pose proof(Forall_inv Width)as F;pose proof(Forall_inv_tail Width)as G.
 assert(S:T.fits(length(start x))t)by(now rewrite F).
 assert(Tail:T.fits h(T.write(start x)(value x)t))by(rewrite <-F;apply T.update_shape,S).
 cbn [fill];rewrite(@IH h _ k G Tail K ltac:(intro T0;apply Not;right;exact T0)).
 rewrite (@T.read_write _ _ t S k (eq_trans F(eq_sym K)));destruct(list_eq_dec Bool.bool_dec(start x)k);[subst;exfalso;apply Not;left;reflexivity|reflexivity].
Qed.
Theorem lookup xs:forall h t z,Forall(fun x=>length(start x)=h)xs->NoDup(keys xs)->T.fits h t->In z xs->T.read(start z)(fill xs t)=Some(value z).
Proof. induction xs as[|x xs IH];intros h t z Width N Fits In0;[contradiction|].
 pose proof(Forall_inv Width)as L;pose proof(Forall_inv_tail Width)as G;inversion N as[|? ? Fresh ND];subst.
 assert(S:T.fits(length(start x))t)by(now rewrite L).
 assert(Tail:T.fits h(T.write(start x)(value x)t))by(rewrite <-L;apply T.update_shape,S).
 cbn [fill];destruct In0 as[<-|Deep].
 - rewrite(@untouched xs h _ _ G Tail L Fresh),(@T.read_write _ _ t S (start x)eq_refl).
   destruct(list_eq_dec Bool.bool_dec(start x)(start x));congruence.
 - apply(@IH h _ z G ND Tail Deep).
Qed.
Lemma subtree_positions t:forall i,map (@snd _ _)(OccurrenceViews.roots t i)=seq i(ClosedTarget.size t).
Proof. induction t;intro pos;try reflexivity;cbn [OccurrenceViews.roots map snd ClosedTarget.size];rewrite map_app,IHt1,IHt2;cbn [seq];f_equal;rewrite seq_app;reflexivity. Qed.
Lemma forest_positions ts:forall i,map (@snd _ _)(B.sites i ts)=seq i(length(F.text ts)).
Proof. induction ts;intro i;[reflexivity|];change(map (@snd _ _)(OccurrenceViews.roots a i++B.sites(i+ClosedTarget.size a)ts)=seq i(length(Intervals.prefix a++F.text ts)));
 rewrite map_app,subtree_positions,IHts,length_app,Intervals.prefix_length,seq_app;reflexivity. Qed.
Lemma sites_distinct f rs ts:length(F.text ts)<2^f->NoDup(keys(map(at_pos f rs)(B.sites 0 ts))).
Proof. intro Cap;unfold keys;rewrite map_map;change(NoDup(map(fun z=>digits f(snd z))(B.sites 0 ts)));
 rewrite <-(map_map (@snd _ _) (digits f)),forest_positions;apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
 intros i j I J E;apply in_seq in I,J;apply(f_equal NetAdd.number)in E;rewrite !digits_number in E by lia;exact E. Qed.
Lemma site_width f rs ts:Forall(fun z=>length(start z)=f)(map(at_pos f rs)(B.sites 0 ts)).
Proof. rewrite Forall_map;apply Forall_forall;intros [t s] In0;apply digits_length. Qed.
Definition raw_key w(z:nat*nat):=digits w(fst z).
Definition raw_pos w(z:nat*nat):=digits w(snd z)++[false;false].
Definition raw_value w z:T.I.entry:=(tag false,raw_pos w z,raw_pos w z).
Fixpoint raw_fill w (xs:list(nat*nat))t:=match xs with []=>t|z::tl=>raw_fill w tl(T.write(raw_key w z)(raw_value w z)t)end.
Definition raw_entry w (z:nat*nat):entry:=((raw_key w z,raw_pos w z),(raw_pos w z,false)).
Lemma raw_as_fill w xs:forall t,raw_fill w xs t=fill(map(raw_entry w)xs)t.
Proof. induction xs;intro t;[reflexivity|cbn[map raw_fill fill];apply IHxs]. Qed.
Lemma raw_keys f w:RadixArgumentLayout.lib_size f<=2^w->NoDup(map(raw_key w)(RadixJointInput.positions f)).
Proof. intro Fit;unfold raw_key;rewrite <-(map_map (@fst nat nat)(digits w));apply NoDup_map_NoDup_ForallPairs;[|apply RadixArgumentSites.unique_source].
 intros i j I J E;pose proof(RadixArgumentSites.same_sites f)as S;
 apply(Permutation.Permutation_in _ (Permutation.Permutation_sym S))in I,J;destruct(RadixArgumentSites.file_unique f 0)as[_ B0];
 specialize(B0 i I)as IB;specialize(B0 j J)as JB;apply(f_equal number)in E;rewrite !digits_number in E by lia;exact E. Qed.
Lemma raw_lookup xs w z:NoDup(map(raw_key w)xs)->In z xs->T.read(raw_key w z)(raw_fill w xs T.Empty)=Some(raw_value w z).
Proof. intros N At;rewrite raw_as_fill;apply(@lookup _ w T.Empty(raw_entry w z)).
 - rewrite Forall_map;apply Forall_forall;intros;apply digits_length.
 - unfold keys;rewrite map_map;exact N.
 - constructor.
 - now apply in_map.
Qed.
Lemma numeric_pad w p:p<2^w->digits w p++[false;false]=digits(S(S w))p.
Proof. intro B0;apply T.digits_unique;[rewrite length_app,!digits_length;cbn;lia|].
 rewrite number_app,!digits_number;cbn[number Nat.b2n];cbn[Nat.pow]in *;lia. Qed.
Definition rows f rs ts:=map(at_pos f rs)(B.sites 0 ts).
Lemma token_count ts:length(B.sites 0 ts)=length(F.text ts).
Proof. pose proof(forest_positions ts 0)as E;apply(f_equal (@length nat))in E;now rewrite length_map,length_seq in E. Qed.
Lemma raw_token f p c:CompactScope.scoped_file f=true->In(p,c)(RadixArgumentLayout.records f 0)->exists k,In(p,k)(RadixJointInput.positions f)/\
 nth_error(B.sites 0(RadixJointBounds.forest f))k=Some(AdaptiveMarker.embed(RecordRequests.erase c),k).
Proof. intros Good Occ;destruct(@RadixArgumentSites.linked f p c Good Occ)as[k[At Root]];exists k;split;auto.
 set(ts:=RadixJointBounds.forest f)in *;rewrite <-(@B.site_roots ts 0)in Root;rewrite nth_error_map in Root;destruct(nth_error (B.sites 0 ts) k)as[[u j]|]eqn:X;try discriminate;injection Root as <-.
 pose proof(forest_positions ts 0)as E;apply(f_equal(fun l=>nth_error l k))in E;rewrite nth_error_map,X in E;cbn[option_map snd]in E;
 assert(L:k<length(F.text ts))by(rewrite <-token_count;apply nth_error_Some;congruence).
 rewrite nth_error_seq,(proj2(Nat.ltb_lt _ _)L)in E;cbn [Nat.add]in E;now injection E as ->. Qed.
Lemma site_fits f rs m sites ids:RadixInternKeys.valid f m rs->Forall2(C.aligned f rs)sites ids->
 Forall(fun z=>length(name z)=f)(map(at_pos f rs)sites).
Proof. intros Good Align;induction Align as[|z i vs is H0 All IH];constructor;auto.
 change(length(C.name f rs(fst z))=f);rewrite(@C.name_exact f m rs _ _ Good H0);destruct H0 as[r[InR[_ <-]]];exact(proj1(Forall_forall _ _)(RadixInternKeys.rows_sized Good)r InR). Qed.
Definition position_db f rs ts:=fill(rows f rs ts)T.Empty.
Definition origin_db w lib:=raw_fill w (RadixJointInput.positions lib)T.Empty.
Theorem argument f rs w lib p c:f=S(S w)->CompactScope.scoped_file lib=true->In(p,c)(RadixArgumentLayout.records lib 0)->
 2*RadixArgumentLayout.lib_size lib<=2^w->exists j,
 let e:=at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase c),j)in
 In(p,j)(RadixJointInput.positions lib) /\ T.read(digits w p)(origin_db w lib)=Some(tag false,start e,start e) /\
 T.read(start e)(position_db f rs(RadixJointBounds.forest lib))=Some(value e) /\
 (closed0 e=true <->ClosedTarget.closed 0(RecordRequests.erase c)).
Proof. intros -> Sc H Cap;destruct(@raw_token lib p c Sc H)as[j [At Site]];exists j;cbv zeta;split;[exact At|];split.
 - pose proof(@raw_lookup _ w(p,j)(@raw_keys lib w ltac:(lia))At)as Lookup;
   unfold origin_db,raw_value,raw_pos,raw_key in *;cbn[fst snd]in Lookup;rewrite numeric_pad in Lookup by(exact(@RadixArgumentSites.offset_fits lib w Cap p j At));exact Lookup.
 - split.
   + eapply (@lookup _ (S(S w)) T.Empty);[apply site_width|apply sites_distinct;rewrite RadixJointBounds.forest_text;apply RadixJointBounds.token_space,Cap|constructor|apply in_map;eapply nth_error_In;exact Site].
   + unfold at_pos,closed0;cbn [fst snd];unfold RadixArgumentSites.flag;rewrite RadixArgumentSites.embedded_depth,Nat.eqb_eq,<-RadixAddressed.required_exact;lia.
Qed.
Print Assumptions argument.
