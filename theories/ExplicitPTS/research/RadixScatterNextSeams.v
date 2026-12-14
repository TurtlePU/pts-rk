From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Sorted Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import GroupMachine NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames
 RadixGatherReads RadixScatterNextResolve RadixScatterNextAtlasStream.
From PTSrk.ExplicitPTS.research Require RadixReplyValues RadixScatterNextPrefixPorts.
Import ListNotations.
Set Implicit Arguments.
Definition accept w lo hi:=negb(hi mod w=?0) && (lo<=?(hi/w)*w).
Fixpoint proposed w lo ns:list nat:=match ns with []=>[]|n::tl=>match tl with []=>[]|_=>
 let hi:=lo+n in let later:=proposed w hi tl in if accept w lo hi then hi/w::later else later end end.
Lemma cut w lo hi b:0<w->(accept w lo hi=true /\ hi/w=b <-> lo<=b*w /\ b*w<hi<S b*w).
Proof. intro W;unfold accept;rewrite Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq,Nat.leb_le;pose proof(index_of_internal_seam w hi b W)as I.
 split;[intros[[N L]V];split;[now rewrite <-V|apply I;auto]|intros[L J];apply I in J as[E N];rewrite E;auto]. Qed.
Lemma exact_blocks w ns:0<w->forall lo b,In b(proposed w lo ns)<->lo<=b*w /\ crosses lo ns(b*w)(S b*w).
Proof. intro W;induction ns as[|n ns IH];intros lo b.
 - split;[contradiction|intros[_ [p [[] _]]]].
 - destruct ns as[|m ns];[split;[contradiction|intros[_ [p [[] _]]]]|].
   set(hi:=lo+n);change(In b(if accept w lo hi then hi/w::proposed w hi(m::ns)else proposed w hi(m::ns))<->
    lo<=b*w /\ exists p,(hi=p \/ In p(seams hi(m::ns))) /\ b*w<p<S b*w).
   destruct(accept w lo hi)eqn:A;cbn [In];rewrite IH.
   + split.
     * intros[E|[L[p[K V]]]];[destruct(proj1(@cut w lo hi b W)(conj A E))as[B H];split;[assumption|exists hi;auto]|split;[unfold hi in L;lia|exists p;auto]].
     * intros [L [p [[<-|K] [Low High]]]];[left;apply (proj2(@cut w lo hi b W));auto|].
       destruct(Nat.le_gt_cases hi(b*w))as [Below|After];[right;split;[assumption|exists p;auto]|].
       left;assert(F:hi<=p)by(exact(seams_lower _ _ _ K));exact(proj2(proj2(@cut w lo hi b W)ltac:(lia))).
   + split.
     * intros[L[p[K V]]];split;[unfold hi in L;lia|exists p;auto].
     * intros[L[p[[<-|K][Low High]]]].
       -- destruct(proj2(@cut w lo hi b W)(conj L(conj Low High)))as [T _];congruence.
       -- assert(F:hi<=p)by(exact(seams_lower _ _ _ K));split;[|exists p;auto].
          destruct(Nat.le_gt_cases hi(b*w));[assumption|]. exfalso;assert(hi<S b*w)by lia;destruct(proj2(@cut w lo hi b W)ltac:(auto))as[T _];congruence.
Qed.
Lemma increasing w ns:0<w->forall lo,StronglySorted lt(proposed w lo ns).
Proof. intro W;induction ns as[|n ns IH];intro lo;[constructor|];destruct ns as[|m ns];[constructor|].
 change(StronglySorted lt(if accept w lo(lo+n)then (lo+n)/w::proposed w(lo+n)(m::ns)else proposed w(lo+n)(m::ns))).
 destruct(accept w lo(lo+n))eqn:A;[constructor;[apply IH|]|apply IH]. apply Forall_forall;intros y Y.
 apply (@exact_blocks w (m::ns) W (lo+n)y)in Y as [Min _];destruct(proj1(@cut w lo(lo+n)((lo+n)/w)W)(conj A eq_refl))as [_ [Less More]];nia.
Qed.
Lemma weak_sorted xs:StronglySorted lt xs->StronglySorted le xs.
Proof. induction 1;constructor;auto;eapply Forall_impl;[|eassumption];intros;lia. Qed.
Lemma strict_nodup xs:StronglySorted lt xs->NoDup xs.
Proof. induction 1 as[|a xs Sorted IH All];constructor;auto;intro I;exact(Nat.lt_irrefl a(proj1(Forall_forall _ _) All _ I)). Qed.
Lemma unique_sorted xs:StronglySorted Nat.le xs->StronglySorted Nat.le(nodup Nat.eq_dec xs).
Proof. induction 1 as[|a xs Sorted IH All];[constructor|];cbn[nodup];destruct(in_dec Nat.eq_dec a xs);[assumption|constructor;[assumption|]].
 apply Forall_forall;intros x I;apply nodup_In in I;exact(proj1(Forall_forall _ _) All _ I). Qed.
Theorem nomination_exact v w:0<w->proposed w 0(widths v)=crossing_blocks 0(widths v)w.
Proof. intro W;apply GroupMachine.sorted_permutation.
 - apply weak_sorted,increasing,W.
 - unfold crossing_blocks;apply unique_sorted;pose proof(RadixScatterNextAtlasStream.ordered_blocks v 0 w)as E;unfold nominated in E;now rewrite endpoints in E.
 - apply NoDup_Permutation;[apply strict_nodup,increasing,W|unfold crossing_blocks;apply NoDup_nodup|]. intro;rewrite exact_blocks,crossing_blocks_exact by assumption;split;[intros [_ H];assumption|intro H;split;[apply Nat.le_0_l|assumption]].
Qed.
Definition mask k f:=repeat true k++repeat false(f-k).
Definition masked (pick:bool) (ms xs:bytes):=map snd(filter(fun p:bool*bool=>Bool.eqb(fst p) pick)(combine ms xs)).
Lemma masked_repeat side b n:forall xs,length xs=n->masked side(repeat b n)xs=if Bool.eqb b side then xs else [].
Proof. induction n;intros[|x xs] H;try discriminate;[destruct(Bool.eqb b side);reflexivity|]. unfold masked in *;cbn [repeat combine filter fst snd];destruct(Bool.eqb b side);cbn[map snd];rewrite IHn by(cbn[length]in H;lia);reflexivity. Qed.
Lemma masked_parts pick k f bs:k<=f->length bs=f->masked pick(mask k f)bs=if pick then firstn k bs else skipn k bs.
Proof. intros K L;unfold mask;rewrite <-(firstn_skipn k bs)at 1;unfold masked;rewrite combine_app by(rewrite repeat_length,length_firstn,L;lia);rewrite filter_app,map_app.
 change(masked pick(repeat true k)(firstn k bs)++masked pick(repeat false(f-k))(skipn k bs)=(if pick then firstn k bs else skipn k bs)).
 rewrite !masked_repeat by(rewrite ?length_firstn,?length_skipn,L;lia);destruct pick;cbn;now rewrite ?app_nil_r. Qed.
Lemma number_take k bs:number(firstn k bs)=number bs mod 2^k.
Proof. destruct(Nat.le_gt_cases k(length bs))as [K|K].
 - rewrite <-(firstn_skipn k bs)at 2;rewrite number_app,length_firstn,Nat.min_l by lia;rewrite Nat.mul_comm,Nat.Div0.mod_add,Nat.mod_small;[reflexivity|pose proof(word_range(firstn k bs))as V;rewrite length_firstn,Nat.min_l in V by lia;exact V].
 - rewrite firstn_all2 by lia;rewrite Nat.mod_small;[reflexivity|eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;lia]]. Qed.
Definition tiny k f a b:=let ms:=mask k f in let p:=digits f a in let q:=digits f b in
 existsb(fun b=>b)(masked true ms q) &&(negb(existsb(fun b=>b)(masked true ms p)) ||
 negb(RadixReplyValues.same_bits(masked false ms p)(masked false ms q))).
Lemma test k f a b:k<=f->a<=b->b<2^f->tiny k f a b=accept(2^k)a b.
Proof. intros K AB B;unfold tiny,accept;rewrite !masked_parts by(rewrite ?digits_length;lia);cbn beta iota.
 assert(E:RadixReplyValues.same_bits(skipn k(digits f a))(skipn k(digits f b))=(a/2^k=?b/2^k)).
 { apply Bool.eq_true_iff_eq;rewrite identical,Nat.eqb_eq;split.
   - intro X;apply (f_equal number)in X;now rewrite !number_drop,!digits_number in X by lia.
   - intro X;apply binary_injective;[now rewrite !length_skipn,!digits_length|now rewrite !number_drop,!digits_number by lia]. }
 rewrite E,!RadixScatterNextPrefixPorts.nonzero_digit,!number_take,!digits_number by lia.
 pose proof(Nat.pow_nonzero 2 k ltac:(lia))as NZ;pose proof(Nat.div_mod a(2^k) NZ)as A;pose proof(Nat.div_mod b(2^k)NZ)as BB.
 pose proof(Nat.mod_upper_bound a(2^k)NZ);pose proof(Nat.mod_upper_bound b(2^k)NZ);pose proof(Nat.Div0.div_le_mono a b(2^k) AB)as Ord.
 destruct(Nat.eqb_spec (b mod 2^k) 0),(Nat.ltb_spec 0(b mod 2^k));cbn[andb negb];try lia;try reflexivity.
 destruct(Nat.eqb_spec (a/2^k)(b/2^k)),(Nat.ltb_spec 0(a mod 2^k)),(Nat.leb_spec a(b/2^k*2^k));cbn[orb negb];try reflexivity;nia.
Qed.
Print Assumptions nomination_exact.
Print Assumptions test.
