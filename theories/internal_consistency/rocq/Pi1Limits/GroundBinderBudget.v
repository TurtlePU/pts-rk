(** Pay each occurrence in the annotated equality proof, including both
    observations and the complete unshared arithmetic leaves. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRProofs DirectRFoundations.
From Pi1Limits Require Import GroundBinderEstimate GroundBinderValue.
From Pi1Limits Require GroundDegreeBoundedSizeLeaves GroundProofAtoms.
Import ListNotations Codes Foundations.
Local Abbreviation L:=GroundDegreeBoundedSizeLeaves.library.
Local Abbreviation value:=GroundProofAtoms.value.
Unset Implicit Arguments.

Lemma fund_constant t M:In t L -> nodes t<=leaf M.
Proof. intro h;pose proof(GroundDegreeBoundedSizeLeaves.stock_entry _ h);unfold leaf;lia. Qed.
Lemma positive M:1<=leaf M.
Proof. unfold leaf;lia. Qed.
Lemma fund_number i M (small:i<=M):
 nodes(numeral i)<=leaf M /\nodes(observed_numeral i)<=leaf M.
Proof. pose proof(leaves i 0 M ltac:(nia));tauto. Qed.

Local Opaque Law_mul_congr Law_add_congr Law_eq_trans Law_succ_congr Law_eq_refl zero successor
 addition multiplication g_zero_proof g_succ_proof g_add_proof g_mul_proof observed_numeral numeral
 Kernel.ground_mul_proof Kernel.ground_add_proof leaf.
Ltac charges M:=
 repeat match goal with
 | |- context[nodes ?t] => is_ground t;let H:=fresh in
   first [assert(H:nodes t<=leaf M)by(apply fund_constant;let xs:=eval unfold L in L in GroundDegreeArithmetic.member t xs)|
     fail 1];let K:=fresh in set(K:=nodes t)in *;clearbody K
 end.
Ltac expand_nodes:=cbv beta iota zeta delta [dS dA dM gS gA gM eR eT eSucc eAdd eMul apps fold_left];cbn [nodes].
Lemma fee_binary times x y gx gy i j l r M z
 (numbers:i+j+i*j<=M)
 (size:nodes x<=z /\ nodes y<=z /\ nodes gx<=z /\ nodes gy<=z /\ nodes l<=z /\ nodes r<=z):
 nodes(binary times x y gx gy i j l r)<=256*(1+leaf M+z).
Proof.
 pose proof(leaves i j M numbers)as[ni [oi [add mul]]].
 destruct(fund_number j M ltac:(nia))as[nj oj].
 destruct(fund_number (i+j) M ltac:(nia))as[na oa].
 destruct(fund_number (i*j) M ltac:(nia))as[nm om].
 destruct size as[? [? [? [? [? ?]]]]]. destruct times;unfold binary;expand_nodes;charges M;lia.
Qed.
Theorem priced {k} v (t:FirstOrder.term k) M (fit:forall i,v i<=M):
 nodes(raw v t)<=budget t M /\ nodes(observation v t)<=budget t M /\nodes(witness v t)<=budget t M.
Proof.
 induction t;fold (@value k) in *.
 - pose proof(positive(S M));pose proof(fund_number(v f)(S M) ltac:(pose proof(fit f);lia)).
   cbn [raw observation witness budget magnitude];expand_nodes;charges (S M);repeat split;lia.
 - pose proof(positive(S M));cbn [raw observation witness budget magnitude];expand_nodes;charges (S M);repeat split;lia.
 - set(m:=S(magnitude t M)). pose proof(magnitude_ok v t M fit).
   pose proof(fund_number(value v t)m ltac:(unfold m;lia)).
   cbn [raw observation witness budget magnitude];fold m;expand_nodes;charges m;repeat split;lia.
 - destruct IHt1 as[x [gx l]],IHt2 as[y [gy r]].
   set(m:=basic(magnitude t1 M+magnitude t2 M)).
   pose proof(magnitude_ok v t1 M fit). pose proof(magnitude_ok v t2 M fit).
   assert(paid:value v t1+value v t2+value v t1*value v t2<=m)by(unfold m,basic;nia).
   pose proof(fee_binary false _ _ _ _ _ _ _ _ m (budget t1 M+budget t2 M) paid
     (conj (Nat.le_trans _ _ _ x (Nat.le_add_r _ _)) (conj (Nat.le_trans _ _ _ y (Nat.le_add_l _ _))
        (conj (Nat.le_trans _ _ _ gx (Nat.le_add_r _ _)) (conj (Nat.le_trans _ _ _ gy (Nat.le_add_l _ _))
         (conj (Nat.le_trans _ _ _ l (Nat.le_add_r _ _)) (Nat.le_trans _ _ _ r (Nat.le_add_l _ _))))))))as bill.
   cbn [raw observation witness budget magnitude];fold m;split;[expand_nodes;charges m;lia|split;[expand_nodes;charges m;lia|lia]].
 - destruct IHt1 as[x [gx l]],IHt2 as[y [gy r]].
   set(m:=basic(magnitude t1 M+magnitude t2 M)).
   pose proof(magnitude_ok v t1 M fit). pose proof(magnitude_ok v t2 M fit).
   assert(paid:value v t1+value v t2+value v t1*value v t2<=m)by(unfold m,basic;nia).
   pose proof(fee_binary true _ _ _ _ _ _ _ _ m (budget t1 M+budget t2 M) paid
     (conj (Nat.le_trans _ _ _ x (Nat.le_add_r _ _)) (conj (Nat.le_trans _ _ _ y (Nat.le_add_l _ _))
        (conj (Nat.le_trans _ _ _ gx (Nat.le_add_r _ _)) (conj (Nat.le_trans _ _ _ gy (Nat.le_add_l _ _))
         (conj (Nat.le_trans _ _ _ l (Nat.le_add_r _ _)) (Nat.le_trans _ _ _ r (Nat.le_add_l _ _))))))))as bill.
   cbn [raw observation witness budget magnitude];fold m;split;[expand_nodes;charges m;lia|split;[expand_nodes;charges m;lia|lia]].
Qed.
Print Assumptions priced.
