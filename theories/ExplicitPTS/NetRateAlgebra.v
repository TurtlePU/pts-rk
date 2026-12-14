From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMControllerRate NetWidthAnalysis NetFrontRates.

(** The input length is measured in complete records. Trailing words and
    short files are covered by the additive constants. *)
Record size:=Size {words:nat;bits:nat;height:nat}.
Definition records z:=words z/4.
Definition scale z:=scan_depth(records z+1)+5.
Definition admissible c z:=4+bits z<=c*(scan_depth(records z)+5) /\2^height z<=2*(words z+1).
Definition small c f:=exists C d,forall z,admissible c z->f z<=C*scale z^d.
Definition base mode z:=(records z+1)*width_factor mode(records z).
Definition wide c mode f:=exists C d,forall z,admissible c z->f z<=base mode z*(C*scale z^d).
Lemma positive_scale z:0<scale z. Proof. unfold scale;lia. Qed.
Lemma cut c f g:small c g->(forall z,admissible c z->f z<=g z)->small c f.
Proof. intros [C [d E]] S;exists C,d;intros z Z;eapply Nat.le_trans;[apply S|apply E];assumption. Qed.
Lemma fixed c k:small c(fun _=>k).
Proof. exists k,0;intros;cbn [Nat.pow];lia. Qed.
Lemma unit c:small c scale.
Proof. exists 1,1;intros;cbn [Nat.pow];lia. Qed.
Lemma multiplying c f g:small c f->small c g->small c(fun z=>f z*g z).
Proof. intros [C [d E]] [K [p P]];exists(C*K),(d+p);intros z Z;rewrite Nat.pow_add_r;specialize(E z Z);specialize(P z Z);eapply Nat.le_trans;[apply Nat.mul_le_mono;[exact E|exact P]|nia]. Qed.
Lemma raised c f n:small c f->small c(fun z=>f z^n).
Proof. intro F;induction n;[apply(fixed c 1)|change(small c(fun z=>f z*f z^n));now apply multiplying]. Qed.
Lemma adding c f g:small c f->small c g->small c(fun z=>f z+g z).
Proof. intros [C [d E]] [K [p P]];exists(C+K),(d+p);intros z Z;rewrite Nat.mul_add_distr_r;apply Nat.add_le_mono;
 [eapply Nat.le_trans;[apply E,Z|]|eapply Nat.le_trans;[apply P,Z|]];apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;pose proof(positive_scale z);lia. Qed.
Lemma maximum c f g:small c f->small c g->small c(fun z=>Nat.max(f z)(g z)).
Proof. intros F G;eapply cut;[apply(adding c f g F G)|intros;cbn beta;lia]. Qed.
Lemma wide_cut c mode f g:wide c mode g->(forall z,admissible c z->f z<=g z)->wide c mode f.
Proof. intros [C [d E]] S;exists C,d;intros z Z;eapply Nat.le_trans;[apply S|apply E];assumption. Qed.
Lemma wide_base c mode:wide c mode(base mode).
Proof. exists 1,0;intros;cbn [Nat.pow];lia. Qed.
Lemma wide_plus c mode f g:wide c mode f->wide c mode g->wide c mode(fun z=>f z+g z).
Proof. intros [C [d E]] [K [p P]];exists(C+K),(d+p);intros z Z;rewrite Nat.mul_add_distr_r,Nat.mul_add_distr_l;apply Nat.add_le_mono;
 [eapply Nat.le_trans;[apply E,Z|]|eapply Nat.le_trans;[apply P,Z|]];do 2 apply Nat.mul_le_mono_l;apply Nat.pow_le_mono_r;pose proof(positive_scale z);lia. Qed.
Lemma wide_mul c mode f g:wide c mode f->small c g->wide c mode(fun z=>f z*g z).
Proof. intros [C [d E]] [K [p P]];exists(C*K),(d+p);intros z Z;rewrite Nat.pow_add_r;specialize(E z Z);specialize(P z Z);eapply Nat.le_trans;[apply Nat.mul_le_mono;[exact E|exact P]|nia]. Qed.
Lemma base_pos mode z:1<=base mode z.
Proof. unfold base,width_factor;destruct mode;nia. Qed.
Lemma any_small c mode f:small c f->wide c mode f.
Proof. intros [C [d E]];exists C,d;intros z Z;pose proof(E z Z);pose proof(base_pos mode z);nia. Qed.
Lemma wide_records c mode:wide c mode(fun z=>records z+1).
Proof. eapply wide_cut;[apply wide_base|];intros;unfold base,width_factor;destruct mode;nia. Qed.
Lemma log_wide c mode f:wide c mode f->small c(fun z=>Nat.log2_up(f z)).
Proof. intros [K [d Lim]];set(k:=word_bits K);exists(k+2+d),1;intros z Z;set(s:=scale z);set(n:=records z);
 assert(N:n+1<=2^s)by(eapply Nat.le_trans;[apply covers|apply Nat.pow_le_mono_r;unfold s,scale,n;lia]);
 assert(X:width_factor mode n<=n+1)by(unfold width_factor;destruct mode;pose proof(Nat.sqrt_spec n);nia).
 assert(S:s<=2^s)by(pose proof(unary_exp s);lia);assert(K0:K<=2^k)by(pose proof(fits_bits K)as Fit;change(K<2^k)in Fit;lia).
 assert(W:base mode z<=2^(s+s))by(unfold base;fold n;rewrite Nat.pow_add_r;apply Nat.mul_le_mono;lia).
 pose proof(Lim z Z)as F;fold s in F;assert(U:f z<=2^(s+s+(k+s*d))).
 { eapply Nat.le_trans;[exact F|rewrite !(Nat.pow_add_r _ _ (k+s*d)),(Nat.pow_add_r 2 k),Nat.pow_mul_r;apply Nat.mul_le_mono;[exact W|apply Nat.mul_le_mono;[exact K0|now apply Nat.pow_le_mono_l]]]. }
 destruct(f z)as [|v];[cbn;lia|apply Nat.log2_up_le_pow2;[lia|eapply Nat.le_trans;[exact U|apply Nat.pow_le_mono_r;pose proof(positive_scale z);fold s in H;cbn [Nat.pow];nia]]]. Qed.
