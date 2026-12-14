(** Decode a standard hierarchy graph. Finite search chooses the value of V;
    only the first two conjuncts of the checker enter this construction. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Hw Require Import HSetoidSemantics.
From Uniform Require Import Language GroundLogic Certificates FiniteTable.
From Uniform Require Validation.
From TableHierarchy Require Check.
Import ListNotations.
Definition bank := nat->nat.
Definition edge (b:bank) := Validation.entry (b 1)(b 3).
Definition member (b:bank) := Validation.entry (b 1)(b 2).
Definition test c p x y := p mod (divisor c (address x y)) =? 0.
Lemma test_spec c p x y : test c p x y = true <-> Validation.entry c p x y.
Proof. unfold test,Validation.entry. rewrite Nat.eqb_eq. apply Nat.Lcm0.mod_divide. Qed.

Definition chosen (b:bank) i := find (test (b 1)(b 3)i) (seq 0 (S(b 0))).
Definition image b i := match chosen b i with Some j=>j|None=>0 end.
Lemma fits b i : image b i<=b 0.
Proof. unfold image. destruct(chosen b i)as[j|]eqn:E;[|lia]. apply find_some in E as [fit _];apply in_seq in fit;lia. Qed.
Definition graph (b:bank) := (forall i,i<=b 0 -> exists j,j<=b 0 /\ edge b i j) /\
 (forall i j h,i<=b 0->j<=b 0->h<=b 0->edge b i j->edge b i h->j=h).
Lemma from_checked b : Validation.holds b Check.validator -> graph b.
Proof.
 intros [total [single _]]. split.
 - intros i fit;destruct(total i fit) as [j [paid row]]. exists j;split;[exact paid|].
   apply Validation.row_iff in row;try exact row;try discriminate;intros;reflexivity.
 - intros i j h fi fj fh r s. specialize(single i fi j fj h fh).
   apply single;apply Validation.row_iff;try discriminate;try (intros;reflexivity);assumption.
Qed.
Lemma action b i (g:graph b)(fit:i<=b 0) : edge b i (image b i).
Proof.
 unfold image. destruct(chosen b i)as[j|]eqn:E.
 - apply find_some in E as [_ t];now apply test_spec.
 - destruct(proj1 g i fit) as [j [small hit]]. apply test_spec in hit.
   pose proof(find_none _ _ E j (proj2(in_seq (S(b 0)) 0 j) ltac:(lia)));congruence.
Qed.
Lemma read b i j (g:graph b)(fi:i<=b 0)(fj:j<=b 0) : edge b i j <-> j=image b i.
Proof. split;[intro hit;exact(proj2 g i j (image b i) fi fj (fits b i) hit (action b i g fi))|intros ->;now apply action]. Qed.

Definition point (b:bank) := {i:nat | i<=b 0}.
Definition val {b} (x:point b) := proj1_sig x.
Definition at_ b x (fit:x<=b 0) : point b := exist _ x fit.
Definition model b : h_setoid_structure := {|
 hs_carrier:=point b; hs_equality:=fun x y=>val x=val y;
 hs_membership:=fun x y=>member b (val x)(val y);
 hs_hierarchy:=fun x=>at_ b (image b (val x))(fits b (val x));
 hs_default:=at_ b 0 (Nat.le_0_l _) |}.
Print Assumptions from_checked.
Print Assumptions read.
