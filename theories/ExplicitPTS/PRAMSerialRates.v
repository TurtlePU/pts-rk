From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBitVerdict NetWords NetBits NetFrontRates NetFraming NetRateAlgebra PRAMScan PRAMControllerRate Serial.
Import ListNotations.
Definition physical_size c n:=Size n (width c n) (Nat.log2_up n).
Definition word_base (mode:bool) n:=(n+1)*width_factor mode n.
Lemma quarter_upper n:n/4<=n.
Proof. apply Nat.div_le_upper_bound;lia. Qed.
Lemma poly_scale c n:scale (physical_size c n)<=7*level n.
Proof. set(h:=Nat.log2_up n);pose proof(binary_capacity n)as U;fold h in U.
 assert(H:n/4+1<=2^S h)by(rewrite Nat.pow_succ_r';pose proof(quarter_upper n);pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia).
 apply Nat.log2_le_mono in H;rewrite Nat.log2_pow2 in H by lia;unfold physical_size,scale,records,level,scan_depth;cbn [words];fold h;lia. Qed.
Lemma base_mono mode n k:n<=k->word_base mode n<=word_base mode k.
Proof. intro N;unfold word_base;apply Nat.mul_le_mono;[lia|unfold width_factor;destruct mode;[lia|apply le_n_S,Nat.sqrt_le_mono,N]]. Qed.
Lemma base_here mode c n:base mode (physical_size c n)<=word_base mode n.
Proof. apply base_mono,quarter_upper. Qed.
Lemma base_min mode n:n+1<=word_base mode n.
Proof. unfold word_base,width_factor;destruct mode;nia. Qed.
Lemma level_min n d:1<=level n^d.
Proof. apply Nat.neq_0_lt_0,Nat.pow_nonzero;unfold level;lia. Qed.
Lemma log_mono n k:n<=k->level n<=level k.
Proof. intro H;unfold level;pose proof(Nat.log2_up_le_mono _ _ H);lia. Qed.
Lemma transfer mode c A d:exists C,forall n r v,r<=A*scale(physical_size c n)^d->
 v<=base mode(physical_size c n)*(A*scale(physical_size c n)^d)->
 r<=C*(n+1) /\ v<=C*word_base mode n*level n^d.
Proof.
 destruct(absorb_power d)as [b Abs];set(a:=A*7^d);exists(a*(2*b+1));intros n r v R V.
 pose proof(poly_scale c n)as H;apply (Nat.pow_le_mono_l _ _ d) in H;rewrite Nat.pow_mul_l in H.
 assert(F:A*scale(physical_size c n)^d<=a*level n^d)by(unfold a;nia).
 assert(G:level n^d<=b*(2*(n+1))).
 { specialize(Abs (Nat.log2_up n));replace(Nat.log2_up n+1)with(level n)in Abs by(unfold level;lia);
   eapply Nat.le_trans;[exact Abs|apply Nat.mul_le_mono_l,padded_capacity]. }
 assert(B:base mode(physical_size c n)*(A*scale(physical_size c n)^d)<=word_base mode n*(a*level n^d)).
 { apply Nat.mul_le_mono;[apply base_here|exact F]. }
 split.
 - eapply Nat.le_trans;[exact R|];eapply Nat.le_trans;[exact F|];eapply Nat.le_trans;[apply Nat.mul_le_mono_l,G|nia].
 - eapply Nat.le_trans;[exact V|];eapply Nat.le_trans;[exact B|];replace (word_base mode n*(a*level n^d))with(a*word_base mode n*level n^d)by nia.
   apply Nat.mul_le_mono_r,Nat.mul_le_mono_r;nia.
Qed.
Lemma priced_words c n:bits c n<=(c+c)*(n+1)*level n.
Proof. pose proof(binary_width c n) as W;change(n*width c n<=(c+c)*(n+1)*level n);unfold level;nia. Qed.
Lemma chunks_of ws k:Forall(fun w:list bool=>length w=k) ws->chunks (length ws) k (concat ws)=ws.
Proof. induction 1;[reflexivity|cbn [concat length chunks];rewrite <-H,firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag;cbn;rewrite app_nil_r,H,IHForall;reflexivity]. Qed.
Lemma framing_unique c xs ys:2<=c->concat xs=concat ys->
 Forall(fun w:list bool=>length w=width c(length xs))xs->
 Forall(fun w:list bool=>length w=width c(length ys))ys->xs=ys.
Proof. intros C E X Y;pose proof(length_uniform _ _ X)as L;pose proof(length_uniform _ _ Y)as R;rewrite E in L.
 assert(D:bits c(length xs)=bits c(length ys))by(exact(eq_trans (eq_sym L) R)).
 assert(N:length xs=length ys)by(destruct(Nat.lt_trichotomy (length xs)(length ys))as [S|[S|S]];[pose proof(length_gap _ _ _ C S)| |pose proof(length_gap _ _ _ C S)];lia).
 rewrite <-(chunks_of xs _ X),<-(chunks_of ys _ Y)at 1;now rewrite E,N.
Qed.
