(** Each arithmetic recursion writes its recursive proof exactly once.
    The bounds count the unshared argument and proof annotations as well. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRProofs.
From Pi1Limits Require Import GroundDegreeObservationSize.
Import ListNotations Codes.
Unset Implicit Arguments.

Definition library := [Domain;Good;G;Equality;Order;zero;successor;addition;multiplication;
 g_zero_proof;g_succ_proof;g_add_proof;g_mul_proof;Law_eq_refl;Law_eq_sym;Law_eq_trans;
 Law_order_refl;Law_order_trans;Law_order_congr;Law_mul_congr;Law_add_congr;
 Law_mul_zero_right;Law_mul_zero;Law_le_mul_left;Law_le_mul_right;Law_le_add_left;
 Law_le_add_right;Law_le_succ;Law_succ_congr;Law_add_succ;Law_add_zero;Law_mul_succ;Bottom].
Definition stock := S(fold_right (fun t k=>nodes t+k) 0 library).
Lemma stock_entry t : In t library -> nodes t<=stock.
Proof.
 unfold stock;generalize library;intro xs;induction xs as [|a xs ih];cbn [In fold_right];[tauto|].
 intros [<-|inside];[lia|specialize(ih inside);lia].
Qed.
Definition numerals N := S N*S stock.
Definition observed N := S N*(3+stock+numerals N).
Definition frame N := 256*(1+stock+numerals N+observed N).
Definition sums N := S N*frame N.
Definition products N := S N*(frame N+sums N).

Ltac select_entry t xs := lazymatch xs with
 |t :: _=>now left
 |_ :: ?tl=>right;select_entry t tl end.
Ltac library_entry t := apply stock_entry;let xs:=eval unfold library in library in select_entry t xs.
Local Opaque stock.
Lemma numeral_bound i N : i<=N -> nodes(numeral i)<=numerals N.
Proof.
 intro hi;rewrite numeral_size;unfold numerals.
 assert(z:nodes zero<=stock) by library_entry zero.
 assert(s:nodes successor<=stock) by library_entry successor. nia.
Qed.
Lemma observed_bound i N : i<=N -> nodes(Kernel.observed_numeral i)<=observed N.
Proof.
 intro hi;unfold observed. enough (nodes(Kernel.observed_numeral i)<=S i*(3+stock+numerals N)) by nia.
 induction i;cbn [Kernel.observed_numeral Kernel.gS Kernel.apps fold_left nodes].
 - assert(z:nodes g_zero_proof<=stock) by library_entry g_zero_proof. lia.
 - specialize(IHi ltac:(lia));pose proof(numeral_bound i N ltac:(lia)).
   assert(s:nodes g_succ_proof<=stock) by library_entry g_succ_proof. nia.
Qed.

Local Opaque Domain Good G Equality Order zero successor addition multiplication
 g_zero_proof g_succ_proof g_add_proof g_mul_proof Law_eq_refl Law_eq_sym Law_eq_trans
 Law_order_refl Law_order_trans Law_order_congr Law_mul_congr Law_add_congr Law_mul_zero_right
 Law_mul_zero Law_le_mul_left Law_le_mul_right Law_le_add_left Law_le_add_right Law_le_succ
 Law_succ_congr Law_add_succ Law_add_zero Law_mul_succ Bottom numeral Kernel.observed_numeral.

Ltac indices_only := repeat match goal with
 | h:context[nodes _] |- _ => clear h end; nia.
Ltac remember_once e :=
 let v:=fresh "count" in set (v:=e) in *;clearbody v.
Ltac price N :=
 repeat lazymatch goal with
 | |- context[nodes(Kernel.observed_numeral ?i)] =>
   let H:=fresh in pose proof(observed_bound i N ltac:(indices_only))as H;remember_once (nodes(Kernel.observed_numeral i))
 | |- context[nodes(numeral ?i)] =>
   let H:=fresh in pose proof(numeral_bound i N ltac:(indices_only))as H;remember_once (nodes(numeral i))
 end.
Ltac pay_constants :=
 repeat match goal with |- context[nodes ?t] => is_ground t;
  let H:=fresh in assert(H:nodes t<=stock) by library_entry t;remember_once (nodes t) end.
Ltac unfold_fields := cbn [Kernel.dS Kernel.dA Kernel.dM Kernel.gS Kernel.gA Kernel.gM
 Kernel.eR Kernel.eT Kernel.eSucc Kernel.eAdd Kernel.lR Kernel.lT Kernel.lSucc Kernel.apps fold_left nodes].
Lemma sum_bound i j N : i+j<=N -> nodes(Kernel.ground_add_proof i j)<=S i*frame N.
Proof.
 induction i;intro room;cbn [Kernel.ground_add_proof];unfold_fields.
 - price N;pay_constants;unfold frame;nia.
 - specialize(IHi ltac:(lia)). price N. pay_constants. unfold frame in *. nia.
Qed.
Lemma order_bound i j N : i<=N -> j<=N -> nodes(Kernel.ground_order_proof i j)<=S j*frame N.
Proof.
 induction j;intros ix jx;cbn [Kernel.ground_order_proof].
 - unfold_fields;pay_constants;unfold frame;nia.
 - specialize(IHj ix ltac:(lia));destruct(i=?S j);unfold_fields;price N;pay_constants;unfold frame in *;nia.
Qed.
Lemma product_bound i j N : i+j+i*j<=N -> nodes(Kernel.ground_mul_proof i j)<=S i*(frame N+sums N).
Proof.
 induction i;intro room;cbn [Kernel.ground_mul_proof];unfold_fields.
 - price N;pay_constants;unfold frame;nia.
 - specialize(IHi ltac:(nia)). pose proof(sum_bound j (i*j) N ltac:(nia))as add.
   assert(bill:nodes(Kernel.ground_add_proof j (i*j))<=sums N)by(unfold sums;nia).
   remember_once (nodes(Kernel.ground_add_proof j (i*j))).
   remember_once (nodes(Kernel.ground_mul_proof i j)).
   price N. pay_constants.
   rewrite Nat.mul_succ_l. remember_once (S i*(frame N+sums N)).
   clear add room. unfold frame. lia.
Qed.
Print Assumptions sum_bound.
Print Assumptions product_bound.
Print Assumptions order_bound.
