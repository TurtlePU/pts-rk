From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget BlockNames PRAMNames.
From PTSrk.ExplicitPTS.research Require Import RadixPlainLevels SparseViewNames RadixGroups RadixLevelGather.
From PTSrk.ExplicitPTS.research Require RadixOccurrenceGroups.
Import ListNotations.
Set Implicit Arguments.
Definition cell(data_:list nat)j p:=read_name(plain data_ j)(Original p).
Lemma read_slice {A}(d:A)(xs:list A)p w i:i<w->p+w<=length xs->
 nth i(slice xs p w)d=nth(p+i)xs d.
Proof. intros I W;unfold slice.
 assert(E:nth_error(firstn w(skipn p xs))i=nth_error xs(p+i)).
 { rewrite nth_error_firstn,(proj2(Nat.ltb_lt _ _)I),nth_error_skipn;f_equal;lia. }
 rewrite !nth_error_nth' with(d:=d)in E by(rewrite ?length_firstn,?length_skipn;lia);now injection E.
Qed.
Lemma slice_points {A}(d:A)(xs:list A)p q w:p+w<=length xs->q+w<=length xs->
 (slice xs p w=slice xs q w <-> forall i,i<w->nth(p+i)xs d=nth(q+i)xs d).
Proof.
 intros P Q;split.
 - intros Eq i I;rewrite <-(@read_slice A d xs p w i I P),<-(@read_slice A d xs q w i I Q),Eq;reflexivity.
 - intro All;apply nth_ext with(d:=d)(d':=d).
   + unfold slice;rewrite !length_firstn,!length_skipn;lia.
   + intros i I;unfold slice in I;rewrite length_firstn,length_skipn in I;
     rewrite !read_slice by lia;apply All;lia.
Qed.
Lemma block data_ j p q:p+2^j<=length data_->q+2^j<=length data_->
 (cell data_ j p=cell data_ j q <-> slice data_ p(2^j)=slice data_ q(2^j)).
Proof.
 intros P Q;unfold cell,plain;rewrite !gathered_reads.
 pose proof(@sparse_names_exact data_ 0 [] radix_pair_rank radix_pair_rank_exact j (Original p)(Original q) Logic.I Logic.I)as E.
 unfold read,resolve,canonical in E;rewrite !Nat.min_l in E by lia.
 rewrite E;unfold same,token,literal;rewrite (@slice_points _ 0 data_ p q (2^j) P Q);reflexivity.
Qed.
Definition signature(data_:list nat)p n:=
 let j:=Nat.log2 n in (n,(cell data_ j p,cell data_ j(p+(n-2^j)))).
Lemma signatures data_ p q n:0<n->p+n<=length data_->q+n<=length data_->
 (signature data_ p n=signature data_ q n <->slice data_ p n=slice data_ q n).
Proof.
 intros N P Q;set(j:=Nat.log2 n);set(w:=2^j);set(r:=n-w).
 pose proof(Nat.log2_spec n N)as B;change(w<=n<2*w)in B.
 assert(H:cell data_ j p=cell data_ j q <->slice data_ p w=slice data_ q w)by(apply block;lia).
 assert(T:cell data_ j(p+r)=cell data_ j(q+r)<->slice data_ (p+r) w=slice data_(q+r) w)
   by(apply block;unfold r,w,j in *;lia).
 assert(A:forall p, slice data_ p n=slice data_ p r++slice data_(p+r) w).
 { intro z;replace n with (r+w) at 1 by(unfold r;lia);apply slice_split. }
 unfold signature;fold j w r;split.
 - intro E;injection E as Head Tail;apply H in Head;apply T in Tail;rewrite !A,Tail.
   f_equal;rewrite (short_prefix data_ p r w),(short_prefix data_ q r w) by(unfold r;lia);now rewrite Head.
 - intro Same;assert(Head:slice data_ p w=slice data_ q w)by(rewrite (short_prefix data_ p w n),(short_prefix data_ q w n) by lia;now rewrite Same).
   assert(Small:slice data_ p r=slice data_ q r)by(rewrite (short_prefix data_ p r n),(short_prefix data_ q r n)by(unfold r;lia);now rewrite Same).
   rewrite !A,Small in Same;apply app_inv_head in Same;apply H in Head;apply T in Same;now rewrite Head,Same.
Qed.
Lemma word_slice text p n:slice(map token_word text)p n=map token_word(slice text p n).
Proof. unfold slice;now rewrite skipn_map,firstn_map. Qed.
Lemma words_injective xs ys:map token_word xs=map token_word ys->xs=ys.
Proof. revert ys;induction xs as [|x xs IH];intros [|y ys] E;try discriminate;[reflexivity|];injection E as A B;f_equal;[apply token_word_inj,A|apply IH,B]. Qed.
Theorem subtree_keys text x y p q:RadixOccurrenceGroups.placed text x p->RadixOccurrenceGroups.placed text y q->
 (signature(map token_word text)p(ClosedTarget.size x)=signature(map token_word text)q(ClosedTarget.size y) <->x=y).
Proof.
 intros PX PY;destruct(RadixOccurrenceGroups.placed_bounds PX)as [P X],(RadixOccurrenceGroups.placed_bounds PY)as [Q Y].
 assert(N:0<ClosedTarget.size x)by(destruct x;cbn;lia).
 split.
 - intro Eq;pose proof(f_equal (@fst nat(nat*nat))Eq)as L;change(ClosedTarget.size x=ClosedTarget.size y)in L.
   rewrite <-L in Q,Y,Eq;apply signatures in Eq;try (rewrite ?length_map;lia).
   rewrite !word_slice,X,Y in Eq;apply prefix_inj,words_injective,Eq.
 - intros <-;apply signatures;try(rewrite ?length_map;lia);rewrite !word_slice,X,Y;reflexivity.
Qed.
Print Assumptions subtree_keys.
