From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixGroups SparseViewNames
 RadixLevel RadixLevelGather RadixLookup RadixLevelNames RadixGatherReads.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixReplyValues RadixGatherPorts RadixGatherPairPorts RadixRankBits RadixScatterNext RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Local Abbreviation bits_:=(list bool).
Local Abbreviation width:=RadixLevelGather.aw.
Local Abbreviation addr:=RadixScatterNextInputs.key_field.
Local Abbreviation value_field:=RadixScatterNextInputs.tag_field.
Local Abbreviation addr_width:=RadixScatterNext.address_width.
Local Abbreviation encoded:=RadixLevelNames.saved_name.
Definition consistent (rows:table):=forall s n,In (s,n) rows -> read_name rows s=n.
Lemma labelled_consistent ss pair:consistent(label_level ss pair).
Proof. intros s n P;apply read_uniform;[exact(in_map fst _ _ P)|].
 intros k M;rewrite (@level_names ss pair s k M),(@level_names ss pair s n P);reflexivity. Qed.

Fixpoint words (t:RadixRankBits.bank bits_):list(bits_*bits_):=match t with
 |RadixRankBits.lane _ be s=>[(s,rev be)]|RadixRankBits.branch _ _ _ l r=>words l++words r end.
Definition numbers (x:bits_*bits_):=(fst x,number(snd x)).
Definition write_row(x:bits_*bits_):=false::fst x++snd x.
Lemma word_values t:map numbers(words t)=RadixRankBits.result t.
Proof. induction t;[reflexivity|cbn [words RadixRankBits.result];now rewrite map_app,IHt1,IHt2]. Qed.
Lemma writes t:seq_of(RadixScatterNextInputs.raw_writes t)=map write_row(words t).
Proof. induction t;[reflexivity|cbn [RadixScatterNextInputs.raw_writes seq_of words];now rewrite map_app,IHt1,IHt2]. Qed.
Lemma row_width t a:addr_width t a->Forall(fun x=>length(fst x)=a)(words t).
Proof. induction t;intro H;[repeat constructor;exact H|cbn [words];apply Forall_app;split;[apply IHt1|apply IHt2];apply H]. Qed.
Lemma reply_selection a f xs q:
 Forall(fun x=>length(addr a x)=a)xs->length(addr a q)=a->
 RadixGatherPorts.response a f(addr a)(value_field a)xs q=render f(value_field a)
   (last_item(filter(fun x=>code a x=?2*address a q)xs)).
Proof.
 intros Sz Q;rewrite <-(@exact_read a 0 xs q).
 unfold RadixGatherPorts.response,reference,RadixReplyRows.read_payload,check_source.
 destruct(predecessor a xs(address a q))as [x|]eqn:E;[|reflexivity].
 assert(X:In x xs)by (unfold predecessor in E;apply last_member,filter_In in E;tauto).
 assert(Equal:RadixReplyValues.same_bits (addr a q)(addr a x)=(address a q=?address a x)).
 { apply Bool.eq_true_iff_eq;rewrite identical,Nat.eqb_eq;apply iff_sym,RadixDenseRows.numbers_faithful.
   rewrite Q;symmetry;exact(proj1(Forall_forall _ _) Sz x X). }
 rewrite Equal;destruct(address a q=?address a x);reflexivity.
Qed.
Lemma choose_write a k v:length k=a->address a (write_row(k,v))=number k /\ value_field a(write_row(k,v))=v.
Proof. intro W;destruct(RadixScatterNextInputs.mask k v false W)as [_ [K V]];split;[unfold address;change (number(addr a(write_row(k,v)))=number k);apply f_equal;exact K|exact V]. Qed.
Lemma no_query_codes a key q:filter(fun x=>code a x=?2*key)(seq_of(RadixScatterNextInputs.raw_asks q))=[].
Proof. apply filter_empty;intros x I.
 pose proof(RadixScatterNextInputs.filter_asks q)as All;rewrite <-All in I;apply filter_In in I as [_ Ask].
 apply Nat.eqb_neq;intro Eq;apply same_key in Eq as [N _];congruence. Qed.

(** The write order is the preceding rank tree's actual traversal order.
    Duplicate sites are allowed when they carry the same name. *)
Theorem child (coord f:nat) old t qs h home s:
 let a:=width coord in let q:=RadixLevelGather.query coord h home s in
 let raw:=RadixScatterNextInputs.raw t qs in
 RadixRankBits.result t=map(encoded coord)old ->consistent old ->
 Forall(fun p:site*nat=>site_limit(fst p)<2^coord)old ->site_limit s<2^coord ->
 addr_width t a->Forall(fun p:bits_*bits_=>length(fst p)=a)(seq_of qs)->
 number(snd(RadixGatherPairPorts.child_response a f(addr a)(value_field a)(seq_of raw)q))=read_name old s.
Proof.
 intros a q raw Values Agree Old S Addr QS.
 assert(Sz:Forall(fun x=>length(addr a x)=a)(seq_of raw)).
 { 
   unfold raw,RadixScatterNextInputs.raw;cbn [seq_of];apply Forall_app;split.
   - rewrite writes,Forall_map;apply Forall_forall;intros [k v] M;pose proof(proj1(Forall_forall _ _)(@row_width t a Addr)(k,v)M)as K.
     change (length(addr a(false::k++v))=a);rewrite (proj1(proj2(RadixScatterNextInputs.mask k v false K)));exact K.
   - pose proof(@RadixScatterNextInputs.asker_fields a f qs QS)as G.
     eapply Forall_impl;[|exact G];intros x E;apply E. }
 assert(Q:length(addr a q)=a).
 { unfold q,addr,query,a;cbn [tl];rewrite take_bits;apply bits_length. }
 unfold RadixGatherPairPorts.child_response;rewrite reply_selection by assumption.
 unfold raw,RadixScatterNextInputs.raw;cbn [seq_of];rewrite filter_app,no_query_codes,app_nil_r,writes.
 replace (address a q) with (number(bits coord s)) by (symmetry;apply query_address).
 assert(Obs:map numbers(words t)=map(encoded coord)old)by(now rewrite word_values).
 set(F:=fun x=>code a x=?2*number(bits coord s)).
 destruct(last_item(filter F(map write_row(words t))))as [x|]eqn:E.
 - apply last_member,filter_In in E as [I Test];apply in_map_iff in I as [[k v][<- M]].
   pose proof(proj1(Forall_forall _ _)(@row_width t a Addr)(k,v)M)as K;destruct(choose_write k v K)as [Key Val].
   unfold F in Test;apply Nat.eqb_eq,same_key in Test as [_ Code].
   pose proof(in_map numbers _ _ M)as N;rewrite Obs in N;apply in_map_iff in N as [[z n][Names Member]].
   unfold encoded,numbers in Names;cbn [fst snd] in Names;injection Names as Kz Nz;subst k n.
   assert(Z:site_limit z<2^coord)by exact(proj1(Forall_forall _ _) Old (z,number v) Member).
   assert(Same:z=s)by (apply (proj1(@bits_exact coord z s Z S));congruence).
   subst z;cbn [render snd tl];rewrite Val;now symmetry;apply Agree.
 - cbn [render snd tl];rewrite RadixPaddedGather.zero_tail;apply eq_sym,read_absent;intro I.
   apply in_map_iff in I as [[z n][E0 M]];cbn [fst] in E0;subst z.
   pose proof(in_map (encoded coord) _ _ M)as N;rewrite <-Obs in N;apply in_map_iff in N as [[k v][Names L]].
   unfold encoded,numbers in Names;cbn [fst snd] in Names;injection Names as Kz Nz;subst k n.
   apply last_none in E;assert (I:In (write_row(bits coord s,v))(filter F(map write_row(words t)))).
   { apply filter_In;split;[apply in_map;exact L|].
     apply Nat.eqb_eq,same_key;split;[reflexivity|];apply choose_write,bits_length. }
   rewrite E in I;exact I.
Qed.
Print Assumptions child.
