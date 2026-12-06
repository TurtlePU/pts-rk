(** Native completeness of the literal tower coding. Packing the finite prefix
    proves exact standard agreement, not EA totality of superexponentiation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTableDigits
  ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerMeaning.
Module ArithmeticTowerPacking.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerMeaning.ArithmeticTowerMeaning.
Lemma strict_exponent n : n<2^n.
Proof. induction n;cbn [Nat.pow];lia. Qed.
Lemma height_bound h : h<=Bounds.tower h 2.
Proof. induction h;cbn [Bounds.tower];[lia|pose proof (strict_exponent (Bounds.tower h 2));lia]. Qed.
Definition values h:=map (fun i=>Bounds.tower i 2) (seq 0 (S h)).
Lemma values_length h : length (values h)=S h.
Proof. unfold values;rewrite length_map,length_seq;reflexivity. Qed.
Lemma values_nth h i : i<=h->nth i (values h) 0=Bounds.tower i 2.
Proof.
  intro HI;rewrite (@nth_indep nat (values h) i 0 2) by (rewrite values_length;lia).
  change (nth i (map (fun j=>Bounds.tower j 2) (seq 0 (S h))) (Bounds.tower 0 2)=Bounds.tower i 2).
  rewrite (@map_nth nat nat (fun j=>Bounds.tower j 2) (seq 0 (S h)) 0 i).
  rewrite seq_nth by lia;reflexivity.
Qed.
Theorem packed_prefix h : let M:=Bounds.tower h 2 in exists b T,
  b<=S M /\ T<=2^(S M*S M) /\
  forall i,i<=h->digit T b i=Bounds.tower i 2.
Proof.
  intro M;set (b:=S M);set (xs:=values h).
  assert (HX:Forall (fun x=>x<2^b) xs).
  { apply Forall_forall;intros x Hx;unfold xs,values in Hx.
    apply in_map_iff in Hx as [i [<- Hi]];apply in_seq in Hi.
    pose proof (Runtime.tower_height_monotone i h 2 ltac:(lia)) as HV.
    pose proof (strict_exponent (S M));unfold b,M in *;lia. }
  set (T:=pack (2^b) xs).
  assert (HT:T<2^(S M*S M)).
  { pose proof (pack_bound _ _ HX) as HP;rewrite <-Nat.pow_mul_r in HP.
    assert (HB:2^(b*length xs)<=2^(S M*S M)).
    { apply Nat.pow_le_mono_r;[lia|];unfold xs;rewrite values_length;unfold b;
      pose proof (height_bound h);unfold M;nia. }
    unfold T;lia. }
  exists b,T;split;[unfold b;apply Nat.le_refl|];split;[exact (Nat.lt_le_incl _ _ HT)|].
  intros i Hi;apply digit_relation_exact.
  assert (HI:i<length xs) by (unfold xs;rewrite values_length;lia).
  destruct (packed_digit (2^b) xs i (power_positive b) HX HI) as [q [r [k [ET [HR EQ]]]]].
  exists q,r,k;rewrite <-Nat.pow_mul_r in ET,HR.
  assert (HN:nth i xs 0=Bounds.tower i 2) by (apply values_nth;exact Hi).
  rewrite HN in EQ;repeat split;try assumption.
  pose proof (proj1 (Forall_forall _ _) HX (nth i xs 0) (@nth_In nat i xs 0 HI)) as HL.
  rewrite HN in HL;exact HL.
Qed.
Theorem tower_realize h B v : term_value v B=Bounds.tower (term_value v h) 2->holds v (tower h B).
Proof.
  intro EB;set (k:=term_value v h);set (M:=Bounds.tower k 2).
  destruct (packed_prefix k) as [b [T [Hb [HT HD]]]].
  assert (HS:forall i,i<=k->step T b M i).
  { intros i Hi;exists (Bounds.tower i 2);split.
    - apply Runtime.tower_height_monotone,Hi.
    - split;[apply HD,Hi|];destruct i as [|i].
      + left;cbn [Bounds.tower];auto.
      + right;exists i;split;[lia|];split;[reflexivity|];exists (Bounds.tower i 2);split.
        * apply Runtime.tower_height_monotone;lia.
        * split;[apply HD;lia|reflexivity]. }
  unfold tower;cbn [holds];exists M,b,T;split.
  - apply segment_exact;repeat rewrite up3_value;cbn [term_value extend].
    fold k;split;[apply height_bound|];split;[exact Hb|];split;[exact HT|exact HS].
  - apply digit_value;repeat rewrite up3_value;cbn [term_value extend];rewrite EB;apply HD;lia.
Qed.
Corollary tower_exact h B v : holds v (tower h B)<->term_value v B=Bounds.tower (term_value v h) 2.
Proof. split;[apply tower_value|apply tower_realize]. Qed.
End ArithmeticTowerPacking.
Print Assumptions ArithmeticTowerPacking.packed_prefix.
Print Assumptions ArithmeticTowerPacking.tower_realize.
Print Assumptions ArithmeticTowerPacking.tower_exact.
