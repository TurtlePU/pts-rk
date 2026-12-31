From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixScatterNextInputs.
From PTSrk.ExplicitPTS.research Require RadixGatherDirectory RadixRankBits.
Import ListNotations.
Set Implicit Arguments.
Definition shape {A}(t:rope A):=rmap(fun _=>tt)t.
Definition shaped {A}(t:option(rope A)):=option_map shape t.
Lemma shape_pack {A} h (xs:list A):length xs<=2^h->
 shaped(pack_rows h xs)=pack_rows h(repeat tt(length xs)).
Proof. intro Fit;unfold shaped,shape;rewrite <-(indexed_packing h xs Fit).
 rewrite <-RadixScatterPairPorts.indexed_map,indexed_packing by (rewrite length_map;assumption).
 f_equal;clear Fit;induction xs;cbn;congruence.
Qed.
Lemma unique_rope {A}(t:rope A):forall u,shape t=shape u->seq_of t=seq_of u->t=u.
Proof.
 induction t as [x|l L r R];intros [y|p q] S E;try discriminate.
 - cbn [seq_of] in E;injection E as ->;reflexivity.
 - cbn [shape rmap] in S;injection S as SL SR;cbn [seq_of] in E.
   assert(C:length(seq_of l)=length(seq_of p)).
   { rewrite !seq_length;change(shape l=shape p)in SL;pose proof(f_equal (@leaves unit)SL)as K.
     destruct(mapped_shape (fun _:A=>tt)l)as [KL _],(mapped_shape (fun _:A=>tt)p)as [KP _].
     exact (eq_trans(eq_sym KL)(eq_trans K KP)). }
   assert(F:seq_of l=seq_of p).
   { apply (f_equal (firstn(length(seq_of l))))in E.
     rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r in E;rewrite C in E;
     now rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r in E. }
   rewrite F in E;apply app_inv_head in E;f_equal;auto.
Qed.
Definition split_shape(t:rope unit):rope unit:=
 let fix go x:=match x with Leaf _=>Fork(Leaf tt)(Leaf tt)|Fork l r=>Fork(go l)(go r)end in go t.
Lemma cut_repeat k n:firstn k(repeat tt n)=repeat tt(Nat.min k n) /\ skipn k(repeat tt n)=repeat tt(n-k).
Proof. revert n;induction k;intros [|n];cbn;auto;destruct(IHk n)as [L R];rewrite L,R;auto. Qed.
Lemma doubles h n:n<=2^h ->
 pack_rows(S h)(repeat tt(2*n))=option_map split_shape(pack_rows h(repeat tt n)).
Proof.
 revert n;induction h as [|h IH];intros n N.
 - destruct n as [|[|n]];cbn in N;try lia;reflexivity.
 - rewrite (pack_split(S h)),(pack_split h(repeat tt n)).
   repeat rewrite (proj1(cut_repeat _ _));repeat rewrite (proj2(cut_repeat _ _)). change(2^S h)with(2*(2^h)).
   rewrite Nat.mul_min_distr_l,<-Nat.mul_sub_distr_l.
   change (n<=2*(2^h))in N;rewrite !IH by lia.
   destruct(pack_rows h(repeat tt(Nat.min(2^h)n))), (pack_rows h(repeat tt(n-2^h)));reflexivity.
Qed.
Lemma doubled_bank t:shape(fst(RadixGatherDirectory.built t))=split_shape(shape(RadixGatherDirectory.original t)).
Proof. induction t as [b xs s|b c a l L r R];[reflexivity|];exact(f_equal2 (@Fork unit) L R). Qed.
Lemma canonical_queries h t:
 let orig:=RadixGatherDirectory.original t in let q:=fst(RadixGatherDirectory.built t) in
 Some orig=pack_rows h(seq_of orig)->length(seq_of orig)<=2^h->
 Some q=pack_rows(S h)(seq_of q).
Proof.
 intros orig q Canon Cap.
 assert(Q:leaves q=2*leaves orig).
 { clear Canon Cap;induction t as [b bs x|c a v l L r R];[reflexivity|].
   unfold q,orig in *;cbn [RadixGatherDirectory.original RadixGatherDirectory.built RadixGatherDirectory.dir_join fst leaves].
   change (leaves(fst(RadixGatherDirectory.built l))=2*leaves(RadixGatherDirectory.original l))in L.
   change (leaves(fst(RadixGatherDirectory.built r))=2*leaves(RadixGatherDirectory.original r))in R. lia. }
 assert(Count:length(seq_of q)=2*length(seq_of orig))by(now rewrite !seq_length).
 assert(Fit:length(seq_of q)<=2^(S h))by(change (2^S h)with(2*(2^h));lia).
 pose proof(@shape_pack _ (S h)(seq_of q)Fit)as Shape;rewrite Count in Shape;rewrite doubles in Shape by exact Cap.
 rewrite <-(@shape_pack _ h (seq_of orig)Cap),<-Canon in Shape;cbn [shaped option_map] in Shape.
 pose proof(@pack_rows_contents _ (S h)(seq_of q)Fit)as Contents.
 destruct(pack_rows(S h)(seq_of q))as [u|];[|discriminate].
 cbn [shaped option_map] in Shape;injection Shape as Shape.
 f_equal;apply unique_rope;[etransitivity;[apply doubled_bank|exact(eq_sym Shape)]|now symmetry].
Qed.
