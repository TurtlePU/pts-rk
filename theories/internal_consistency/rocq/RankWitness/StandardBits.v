(** Write an R deduction for an actual set bit at two standard numerals. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language FiniteTable Certificates GroundLogic RowProof StandardLevel.
From HierarchyTest Require Graphs.
Import FirstOrder FunctionalSyntax.

Local Ltac cell := apply yes; [discriminate|discriminate|stable|stable|].

Local Lemma increments v (size : 2^(v 0)=v 1)
    (table : represents v 2 3 (v 1) (power_at (v 1))) :
  proves v (increment power (fun a b => Eq b (Plus a a)) (V 0) (V 1)).
Proof.
  apply bounded_intro; [discriminate|intros i fit].
  destruct (Nat.eq_dec i (v 0)) as [last|before].
  - apply vacuous, entails_not_not, eq_yes. exact last.
  - assert (pi : 2^i <= v 1) by (rewrite <-size; apply Nat.pow_le_mono_r; lia).
    assert (ps : 2^S i <= v 1) by (rewrite <-size; apply Nat.pow_le_mono_r; lia).
    assert (limit : v 0 < v 1) by (rewrite <-size; apply Nat.pow_gt_lin_r; lia).
    apply consequent, (put _ _ _ (2^i)), both; [apply le_yes; exact pi|].
    apply (put _ _ _ (2^S i)), both; [apply le_yes; exact ps|].
    apply both; [cell; apply (table i (2^i)); try lia; unfold power_at; now rewrite Nat.min_r|].
    apply both; [cell; apply (table (S i) (2^S i)); try lia; unfold power_at; now rewrite Nat.min_r|].
    apply eq_yes. change (2^S i = 2^i+2^i). cbn; lia.
Qed.

Lemma power_ground v (size : v 1 = 2^(v 0)) : proves v Graphs.power_table.
Proof.
  set (cap := v 1). set (i := v 0).
  assert (larger : i < cap) by (unfold cap,i; rewrite size; apply Nat.pow_gt_lin_r; lia).
  apply both; [apply le_yes; change (1<=cap); lia|].
  apply both; [apply le_yes; change (i<=cap); lia|].
  destruct (encode cap cap (power_at cap) (fun j _ => p_bounded cap j)) as [c [b table]].
  apply (put _ _ _ c), (put _ _ _ b), both.
  - eapply (fun_check _ 2 3 (power_at cap)); [auto|auto|exact table].
  - apply both.
    + cell. apply (table 0 1); try lia. unfold power_at; cbn [Nat.pow]; rewrite Nat.min_r; lia.
    + apply both.
      * cell. apply (table i cap); try lia. unfold power_at,cap,i; rewrite <-size,Nat.min_id; reflexivity.
      * apply increments; [exact (eq_sym size)|exact table].
Qed.

Theorem bit_ground {n} G i a (hit : FiniteCodes.member i a) :
  @derives n G (Graphs.bit (numeral i) (numeral a)).
Proof.
  destruct (Nat.testbit_spec a i) as [r [q [rem value]]].
  unfold FiniteCodes.member in hit. rewrite hit in value.
  change (a = r + (1 + 2*q) * 2^i) in value.
  set (v := fun j => if j =? 16 then a else i).
  assert (proof : proves v Graphs.bit_template).
  { apply (put _ _ _ (2^i)), both; [apply le_yes; change (2^i<=a); nia|].
    apply both; [apply power_ground; reflexivity|].
    apply (put _ _ _ q), both; [apply le_yes; change (q<=a); nia|].
    apply (put _ _ _ r), both; [apply le_yes; change (r<=a); nia|].
    apply both; [apply le_yes; exact (proj2 rem)|].
    apply eq_yes. change (a = S(q+q)*2^i+r). nia. }
  unfold Graphs.bit. eapply eq_ind_r; [exact (proof n G)|].
  apply fm_ext; intro j; unfold v,names; destruct (j=?16); reflexivity.
Qed.

Print Assumptions power_ground.
Print Assumptions bit_ground.
