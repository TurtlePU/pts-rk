From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead
 RadixScatterPair RadixGatherPorts RadixLevelGather RadixPaddedGather RadixOccurrenceGroups RadixOperands
 RadixCatalogCost RadixCatalog SparseViewNames.
From PTSrk.ExplicitPTS.research Require RadixScatterNext RadixScatterPairPorts RadixRankPorts RadixRankBits.
Import ListNotations.
Set Implicit Arguments.
Unset Universe Polymorphism.


Definition key_field aw (x:bytes):=firstn aw(tl x).
Definition tag_field aw (x:bytes):=skipn aw(tl x).
Definition packet aw :=RadixGatherPorts.private aw(key_field aw)(tag_field aw)(tag_field aw).
Fixpoint raw_writes(t:RadixRankBits.bank bytes):rope bytes:=match t with
 |RadixRankBits.lane _ bs s=>Leaf(false::s++rev bs)
 |RadixRankBits.branch _ _ _ l r=>Fork(raw_writes l)(raw_writes r)end.
Definition raw_asks(q:RadixScatterNext.query_bank):=rmap(fun x:bytes*bytes=>true::fst x++snd x)q.
Definition raw t q:=Fork(raw_writes t)(raw_asks q).
Lemma mask aw k v b:length k=aw->RadixLookup.key aw(b::k++v)=b::k /\
 key_field aw(b::k++v)=k /\ tag_field aw(b::k++v)=v.
Proof. intros <-;unfold RadixLookup.key,key_field,tag_field;cbn [tl firstn].
 rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag;cbn;rewrite app_nil_r;auto. Qed.
Lemma encoded_write aw s bs:length s=aw->packet aw(false::s++rev bs)=(false::s,true::false::s++bs).
Proof. intro W;destruct(mask s (rev bs) false W)as [K [C V]].
 unfold packet,RadixGatherPorts.private,RadixReplyRows.encoded;cbn [RadixLookup.ask hd].
 unfold RadixReplyValues.write_raw,emit;cbn [fst snd];now rewrite K,C,V,rev_involutive.
Qed.
Lemma encoded_query aw s home:length s=aw->packet aw(true::s++home)=(true::s,false::false::s++home).
Proof. intro W;destruct(mask s home true W)as [K [C V]].
 unfold packet,RadixGatherPorts.private,RadixReplyRows.encoded;cbn [RadixLookup.ask hd].
 unfold RadixReplyValues.ask_raw,emit;cbn [fst snd];now rewrite K,C,V.
Qed.
Lemma private_writes aw t:RadixScatterNext.address_width t aw->
 rmap(packet aw)(raw_writes t)=RadixScatterNext.writes t.
Proof. induction t as [b bs s|c o a l L r R];intro W;[cbn;now rewrite encoded_write|].
 destruct W as [X Y];cbn [rmap raw_writes RadixScatterNext.writes];now rewrite L,R.
Qed.
Lemma private_queries aw q:Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 rmap(packet aw)(raw_asks q)=RadixScatterNext.queries q.
Proof. induction q as [[s h]|l L r R];intro W.
 - inversion W as [|? ? F _];cbn [fst] in F;cbn [raw_asks rmap RadixScatterNext.queries fst snd];now rewrite encoded_query.
 - apply Forall_app in W as [X Y]. change (Fork(rmap(packet aw)(raw_asks l))(rmap(packet aw)(raw_asks r))=Fork(RadixScatterNext.queries l)(RadixScatterNext.queries r));now rewrite L,R.
Qed.
Theorem private_bank aw t q:RadixScatterNext.address_width t aw->
 Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 RadixGatherPorts.input aw (key_field aw)(tag_field aw)(tag_field aw)(raw t q)=
 Some(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries q)).
Proof. intros W Q;unfold RadixGatherPorts.input,raw;cbn [rmap];fold(packet aw);now rewrite private_queries,private_writes. Qed.
Lemma writer_fields aw vw t:RadixScatterNext.address_width t aw->RadixRankBits.width t vw->
 Forall (RadixReplyRows.size_ok aw vw(key_field aw)(tag_field aw))(seq_of(raw_writes t)).
Proof. induction t as [b bs s|c o a l L r R];intros W V.
 - cbn [seq_of raw_writes];constructor;[|constructor]. destruct(mask s(rev bs)false W) as [_ [F E]];
 unfold RadixReplyRows.size_ok;rewrite F,E,length_rev;auto.
 - destruct W as [WL WR], V as [VL VR];cbn [raw_writes seq_of];rewrite Forall_app;auto.
Qed.
Lemma asker_fields aw vw q:Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 Forall (RadixReplyRows.size_ok aw vw(key_field aw)(tag_field aw))(seq_of(raw_asks q)).
Proof. intro W;unfold raw_asks;rewrite mapped_contents,Forall_map.
 apply Forall_forall;intros [s h] X;specialize(proj1(Forall_forall _ _)W _ X) as F;cbn [fst]in F.
 unfold RadixReplyRows.size_ok;cbn [fst snd];destruct(mask s h true F)as [_ [G E]];rewrite G;split;[exact F|discriminate].
Qed.
Lemma raw_sizes aw vw t q:RadixScatterNext.address_width t aw->RadixRankBits.width t vw->
 Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 Forall(RadixReplyRows.size_ok aw vw(key_field aw)(tag_field aw))(seq_of(raw t q)).
Proof. intros;unfold raw;cbn [seq_of];apply Forall_app;auto using writer_fields,asker_fields. Qed.
Lemma filter_writes t:filter RadixLookup.ask(seq_of(raw_writes t))=[].
Proof. induction t;[reflexivity|cbn [seq_of raw_writes];now rewrite filter_app,IHt1,IHt2]. Qed.
Lemma filter_asks q:filter RadixLookup.ask(seq_of(raw_asks q))=seq_of(raw_asks q).
Proof. induction q as [[s h]|l L r R];[reflexivity|].
 change (filter RadixLookup.ask(seq_of(raw_asks l)++seq_of(raw_asks r))=seq_of(raw_asks l)++seq_of(raw_asks r));rewrite filter_app;exact(f_equal2 (@app bytes) L R).
Qed.
Fixpoint numbered_queries f h i (ss:list site):list(bytes*bytes):=match ss with
 |[]=>[]|s::tl=>(RadixLevelGather.bits f s,digits h i)::numbered_queries f h(S i)tl end.
Lemma numbered_length f h ss:forall i,length(numbered_queries f h i ss)=length ss.
Proof. induction ss;intro;cbn;auto. Qed.
Lemma numbered_fields f h ss:forall i,Forall(fun p:bytes*bytes=>length(fst p)=RadixLevelGather.aw f /\ length(snd p)=h)(numbered_queries f h i ss).
Proof. induction ss;intro;constructor;[split;[apply bits_length|apply digits_length]|apply IHss]. Qed.
Lemma numbered_homes f h ss:forall i,map snd(numbered_queries f h i ss)=map(digits h)(seq i(length ss)).
Proof. induction ss;intro;cbn;[reflexivity|now rewrite IHss]. Qed.
Lemma numbered_targets f h ss:forall i,map fst(numbered_queries f h i ss)=map (RadixLevelGather.bits f) ss.
Proof. induction ss;intro;cbn;[reflexivity|now rewrite IHss]. Qed.
Lemma raw_home aw q t:Forall(fun p:bytes*bytes=>length(fst p)=aw)(seq_of q)->
 map(tag_field aw)(filter RadixLookup.ask(seq_of(raw t q)))=map snd(seq_of q).
Proof. intro W;unfold raw;cbn [seq_of];rewrite filter_app,filter_writes,filter_asks;cbn [List.app].
 unfold raw_asks;rewrite mapped_contents,map_map;apply map_ext_in;intros [s h] M;cbn [fst snd].
 pose proof(proj1(Forall_forall _ _)W _ M)as F;exact(proj2(proj2(mask s h true F))).
Qed.

Definition parents ts j:=SparseViewNames.sites(catalog_bank ts)(padded_atlas ts)(2*2^j).
Definition home_width ts j:=Nat.log2_up(S(length(parents ts j))).
Definition query_rows ts j f:=numbered_queries f (S(home_width ts j)) 0 (child_requests ts j).
Definition request_directory ts j f:=pack_rows (S(home_width ts j))(query_rows ts j f).
Definition site_directory ts j f:=pack_rows (home_width ts j)(map(RadixLevelGather.bits f)(parents ts j)).
Theorem directories ts j f :
 let K:=length(parents ts j) in let h:=home_width ts j in let aw:=RadixLevelGather.aw f in
 K<=2+7*operands_size ts /\ K<=2^h /\
 exists q s,request_directory ts j f=Some q /\ site_directory ts j f=Some s /\
 seq_of q=query_rows ts j f /\ seq_of s=map(RadixLevelGather.bits f)(parents ts j) /\
 leaves q=2*K /\ leaves s=K /\ height q<=S h /\ height s<=h /\
 Forall(fun row:bytes*bytes=>length(fst row)=aw /\ length(snd row)=S h)(seq_of q) /\
 map(fst (B:=bytes))(seq_of q)=map(RadixLevelGather.bits f)(child_requests ts j) /\
 map(snd (A:=bytes))(seq_of q)=map(digits(S h))(seq 0 (2*K)).
Proof.
 intros K h aw. assert(K>0).
 { unfold K,parents,sites;cbn [map seq List.app length];lia. }
 assert (Bound:K<=2+7*operands_size ts) by (apply(@atlas_level_budget ts (S j))).
 assert (Cap:K<=2^h) by(unfold h,home_width,K;apply Nat.lt_le_incl,home_space).
 assert (Q:length(child_requests ts j)=2*K)by (unfold child_requests;apply request_count).
 assert (N:length(query_rows ts j f)=2*K) by (unfold query_rows;rewrite numbered_length;exact Q).
 pose proof(@pack_rows_contents _ (S h)(query_rows ts j f) ltac:(cbn [Nat.pow];nia))as CQ.
 pose proof(@pack_rows_contents _ h(map(RadixLevelGather.bits f)(parents ts j))ltac:(now rewrite length_map))as CS.
 pose proof(@pack_rows_height _ (S h)(query_rows ts j f))as HQ.
 pose proof(@pack_rows_height _ h(map(RadixLevelGather.bits f)(parents ts j)))as HS.
 change(opt_contents(request_directory ts j f)=query_rows ts j f)in CQ;
 change(opt_contents(site_directory ts j f)=map(RadixLevelGather.bits f)(parents ts j))in CS.
 change(opt_height(request_directory ts j f)<=S h)in HQ;change(opt_height(site_directory ts j f)<=h)in HS.
 destruct(request_directory ts j f)as [q|]eqn:R;[|cbn [opt_contents] in CQ;pose proof(eq_trans (eq_sym (f_equal (@length (bytes*bytes)) CQ)) eq_refl)as B;cbn [length] in B;lia].
 destruct(site_directory ts j f)as [s|]eqn:D;[|cbn [opt_contents] in CS;apply(f_equal (@length bytes))in CS;rewrite length_map in CS;cbn [length] in CS;lia].
 cbn [opt_contents] in CQ,CS.

 split;[exact Bound|];split;[exact Cap|]. exists q,s;repeat split;try assumption;try reflexivity.
 - rewrite <-seq_length,CQ,N;reflexivity.
 - rewrite <-seq_length,CS,length_map;reflexivity.
 - rewrite CQ;apply numbered_fields.
 - rewrite CQ;apply numbered_targets.
 - rewrite CQ;unfold query_rows;rewrite numbered_homes,Q;reflexivity.
Qed.
Print Assumptions private_bank.
Print Assumptions directories.

From PTSrk.ExplicitPTS Require Import NetNumerals.
Lemma dense_find {A} h (xs:list A):forall start k,length k=h ->
 start+length xs<=2^h ->start<=number k ->
 RadixScatterPairPorts.locate h start xs k=nth_error xs (number k-start).
Proof.
 induction xs as [|x xs IH];intros start k Wid Cap Le;[destruct(number k-start);reflexivity|].
 cbn [RadixScatterPairPorts.locate];cbn [length] in Cap.
 destruct(eqbits(digits h start)k)as [E|D].
 - rewrite <-E,digits_number,Nat.sub_diag by lia;reflexivity.
 - assert(start<number k).
   { destruct(Nat.eq_dec start(number k))as [E|];[exfalso;apply D|lia].
     apply binary_injective;[rewrite digits_length;lia|rewrite digits_number by lia;exact E]. }
   rewrite (IH (S start) k Wid) by lia;replace(number k-start)with(S(number k-S start))by lia;reflexivity.
Qed.
Lemma pack_empty {A} n:pack_rows n(@nil A)=None.
Proof. destruct n;reflexivity. Qed.
Lemma pack_split {A} n(xs:list A):pack_rows(S n)xs=
 append(pack_rows n(firstn (2^n)xs))(pack_rows n(skipn(2^n)xs)).
Proof. destruct xs;[rewrite firstn_nil,skipn_nil,!pack_empty|];reflexivity. Qed.
Lemma pack_trie {A} n:forall (xs:list A) high (get:list bool->option(rope A)),
 (forall low,length low=n->get(low++high)=option_map Leaf(nth_error xs(number low))) ->
 trie n get high=pack_rows n xs.
Proof.
 induction n as [|n IH];intros xs high get F.
 - specialize(F [] eq_refl);cbn [List.app number] in F;cbn [trie];rewrite F;destruct xs;reflexivity.
 - rewrite pack_split;cbn [trie];apply f_equal2;apply IH;intros low Wid.
   + assert (Sz:length(low++[false])=S n)by(rewrite length_app,Wid;cbn;lia).
     specialize(F (low++[false]) Sz);rewrite <-app_assoc in F;cbn [List.app]in F.
     rewrite F,number_app,Wid;cbn [number Nat.b2n];rewrite Nat.mul_0_r,Nat.add_0_r.
     pose proof(word_range low)as B;rewrite Wid in B;now rewrite nth_error_firstn,(proj2(Nat.ltb_lt _ _) B).
   + assert (Sz:length(low++[true])=S n)by(rewrite length_app,Wid;cbn;lia).
     specialize(F (low++[true]) Sz);rewrite <-app_assoc in F;cbn [List.app]in F.
     rewrite F,number_app,Wid,nth_error_skipn;cbn [number Nat.b2n];f_equal;f_equal;lia.
Qed.
(** A balanced packed sequence builds the same static directory as the
    mathematical key lookup. No exhaustive address search is required. *)
Theorem indexed_packing {A} h(xs:list A):length xs<=2^h->
 RadixScatterPairPorts.indexed h xs=pack_rows h xs.
Proof. intro Cap;unfold RadixScatterPairPorts.indexed;apply pack_trie;intros low Wid;rewrite app_nil_r.
 rewrite dense_find by lia;now rewrite Nat.sub_0_r.
Qed.
Corollary pair_directory ts j f:RadixScatterPairPorts.indexed (home_width ts j)
 (map(RadixLevelGather.bits f)(parents ts j))=site_directory ts j f.
Proof. apply indexed_packing;rewrite length_map;unfold home_width;apply Nat.lt_le_incl,home_space. Qed.
Print Assumptions indexed_packing.

From PTSrk.ExplicitPTS Require Import RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixReplyTraversal.
Lemma word_agents {S:Set} (nil_:S)(cons_:bool->S) :
 forall (w:bytes),let fix build xs:literal S:=match xs with []=>Atom nil_[]|b::tl=>Atom(cons_ b)[build tl]end in
 agents(@material S unit(build w))=Datatypes.S(length w).
Proof. induction w;cbn [length material agents map fold_right Nat.add];[reflexivity|]. rewrite Nat.add_0_r;f_equal;exact IHw. Qed.
Lemma rank_word_size bs:agents(@material _ unit(RadixScatterNext.rank_word bs))=S(length bs).
Proof. apply(@word_agents _ (RadixScatterNext.Rank RadixRankPorts.End)(fun b=>RadixScatterNext.Rank(RadixRankPorts.Bit b))). Qed.
Lemma sort_word_size bs:agents(@material _ unit(RadixScatterNext.sort_word bs))=S(length bs).
Proof. apply(@word_agents _ (RadixScatterNext.Sort RadixPorts.EndKey)(fun b=>RadixScatterNext.Sort(RadixPorts.Digit b))). Qed.
Lemma site_word_size bs:agents(@material _ unit(RadixScatterPairPorts.word bs))=S(length bs).
Proof. apply(@word_agents _ (RadixScatterPairPorts.Sort RadixPorts.EndKey)(fun b=>RadixScatterPairPorts.Sort(RadixPorts.Digit b))). Qed.
Lemma query_geometry q aw h:Forall(fun p:bytes*bytes=>length(fst p)=aw /\ length(snd p)=h)(seq_of q)->
 agents(@material _ unit(RadixScatterNext.asks q))+1=(aw+h+4)*leaves q.
Proof. induction q as [[s w]|l L r R];intro F.
 - inversion F as [|? ? [A B] _];cbn [fst snd]in A,B.
   cbn [RadixScatterNext.asks material agents map fold_right leaves];rewrite rank_word_size,sort_word_size;lia.
 - apply Forall_app in F as [Fl Fr];specialize(L Fl);specialize(R Fr).
   cbn [RadixScatterNext.asks material agents map fold_right leaves];rewrite Nat.mul_add_distr_l;lia.
Qed.
Lemma site_geometry s aw:Forall(fun p:bytes=>length p=aw)(seq_of s)->
 agents(@material _ unit(RadixScatterPairPorts.directory s))+1=(aw+3)*leaves s.
Proof. induction s as [x|l L r R];intro F.
 - inversion F as [|? ? A _];cbn [RadixScatterPairPorts.directory material agents map fold_right leaves];rewrite site_word_size;lia.
 - apply Forall_app in F as [Fl Fr];specialize(L Fl);specialize(R Fr).
   cbn [RadixScatterPairPorts.directory material agents map fold_right leaves];rewrite Nat.mul_add_distr_l;lia.
Qed.
Definition cells ts j f:=match request_directory ts j f,site_directory ts j f with
 |Some q,Some s=>agents(@material _ unit(RadixScatterNext.asks q))+agents(@material _ unit(RadixScatterPairPorts.directory s))
 |_,_=>0 end.
Theorem directory_charge ts j f :cells ts j f<=
 length(parents ts j)*(3*RadixLevelGather.aw f+2*home_width ts j+13).
Proof.
 destruct(directories ts j f)as (_ & _ & q & s & Q & Sd & C & Cs & K & N & H & J & W & _).
 assert (SW:Forall(fun p:bytes=>length p=RadixLevelGather.aw f)(seq_of s)).
 { rewrite Cs,Forall_map;apply Forall_forall;intros;apply bits_length. }
 pose proof(@query_geometry q (RadixLevelGather.aw f)(S(home_width ts j))W)as X;pose proof(@site_geometry s _ SW)as Y.
 pose proof(eq_trans X(f_equal (Nat.mul _) K))as B;pose proof(eq_trans Y(f_equal (Nat.mul _) N))as D. unfold cells;rewrite Q,Sd;nia.
Qed.
Definition field_for_words q:=6+2*NetBits.exponent q.
Lemma coordinate_fits q ts j:operands_size ts<=q->
 Forall(fun s=>site_limit s<2^field_for_words q)(map fst(old_catalog ts j)++child_requests ts j).
Proof. intro Fit;pose proof(coordinate_ceiling ts j)as Bound.
 eapply Forall_impl;[|exact Bound]. intros s X;unfold coord_bound in X;unfold field_for_words.
 pose proof(NetBits.ex_bound q)as [_ High];replace (6+2*NetBits.exponent q) with (6+(NetBits.exponent q+NetBits.exponent q))by lia.
 rewrite !Nat.pow_add_r;change(2^6)with 64;cbn [Nat.pow] in X;nia.
Qed.
Theorem serial_directory_charge ws lib b:parse(records ws)=Some lib->0<b->
 let q:=length ws in let ts:=file_operands lib in let f:=field_for_words q in let n:=Serial.bits b q in
 fold_right Nat.add 0(map(fun j=>cells ts j f)(seq 0 (RadixCatalog.exponent ts)))<=
 1100*(n+1)*Nat.log2_up(n+2).
Proof.
 intros P B q ts f n. pose proof (file_operand_budget lib) as T;pose proof (parse_storage _ _ P) as N.
 unfold records in N;rewrite length_map,length_seq in N.
 assert (Small:operands_size ts<=q)by(unfold ts,q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia).
 set (ell:=NetBits.exponent q). pose proof(NetBits.exponent_pos q)as E;pose proof(NetBits.ex_bound q)as [_ Limit];fold ell in E,Limit.
 assert (Unit:forall j,cells ts j f<=550*((q+1)*ell)).
 { intro j;apply Nat.le_trans with(m:=length(parents ts j)*(3*RadixLevelGather.aw f+2*home_width ts j+13));[apply directory_charge|].
   assert(K:length(parents ts j)<=2+7*q)by(eapply Nat.le_trans;[exact (@atlas_level_budget ts (S j))|lia]).
   assert(H:home_width ts j<=ell+4).
   { unfold home_width;apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change(2^4)with 16;nia. }
   unfold RadixLevelGather.aw,f,field_for_words;fold ell;nia. }
 assert (Sum:forall k,fold_right Nat.add 0(map(fun j=>cells ts j f)(seq 0 k))<=k*(550*((q+1)*ell))).
 { induction k;[reflexivity|]. rewrite seq_S,map_app,fold_right_app;cbn [map fold_right Nat.add].
   rewrite Nat.add_0_r.
   assert (A:forall xs z,fold_right Nat.add z xs=fold_right Nat.add 0 xs+z)by(induction xs;intro z;[reflexivity|cbn;rewrite IHxs;lia]).
   rewrite A;pose proof(Unit k);lia. }
 eapply Nat.le_trans;[apply Sum|]. pose proof(@RadixWork.serial_padding b q B)as Bytes.
 pose proof(@RadixWork.word_count_le_bits b q B)as Words;fold ell n in Bytes,Words.
 assert (Jobs:RadixCatalog.exponent ts<=Nat.log2_up(n+2))by(unfold RadixCatalog.exponent;apply Nat.log2_up_le_mono;lia).
 nia.
Qed.
Print Assumptions serial_directory_charge.
