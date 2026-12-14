(** Exactly the first k+1 numeral axioms hold in V_(k+1). *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lia.
From Hw Require Import Syntax Theories HSetoidSemantics.
From AppendixA Require Import FiniteCodes FiniteModel.

Lemma numeral_lower k n : forall rho, hs_formula_denote (model k) rho (numeral n) ->
  tower n <= val k (rho 0).
Proof.
  induction n as [|n IH]; intros rho H; [apply Nat.le_0_l|].
  cbn [numeral] in H. apply den_ex in H as [x H].
  apply den_and in H as [Hx Hnext].
  specialize (Hnext x). apply den_iff in Hnext. rewrite den_or in Hnext.
  assert (bit : member (val k x) (val k (rho 0))).
  { apply (proj2 Hnext); left; reflexivity. }
  specialize (IH _ Hx). change (tower n <= val k x) in IH.
  cbn [tower]. apply Nat.nlt_ge. intro small.
  pose proof (proj1 (low_bits _ _) small _ bit). lia.
Qed.

Theorem numeral_exact k n rho :
  hs_formula_denote (model k) rho (Ex (numeral n)) <-> n <= k.
Proof.
  rewrite den_ex. split.
  - intros [x H]. pose proof (numeral_lower _ _ _ H) as L.
    change (tower n <= val k x) in L.
    pose proof (bound k x). destruct (le_dec n k); [assumption|].
    pose proof (tower_mono (S k) n ltac:(lia)). lia.
  - intro H. exists (ordinal_element k n H). apply numeral_witness.
Qed.

Print Assumptions numeral_exact.
