(** Same proof number, same independent trace. This file imports no
    consistency deduction. The acceptance hypothesis is used positively. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts
 HStandardNumerals HSmallDomain HFiniteMarginSemantics HNativeFullNatSuppliers
 FullNATInterpretation Theories.
From AppendixA Require FiniteModel.
From PTSHw Require HWFormulaC HWFormulaCodec.
Module M := AppendixA.FiniteModel.
Module E := HWFormulaCodec.EA.
Module C := HWFormulaC.CheckArith.

Definition accepts p w :=
 E.holds (E.extend w (E.extend p (fun _ => 0))) (E.embed C.A).
Definition target := full_nat_translation 0 HWFormulaC.encoded_C.

Lemma ordinal_name k (classic : h_classical) i (fit : i <= k) :
 hsn_numeral (M.model k) i (M.ordinal_element k i fit).
Proof.
 pose (rho := fun _ : nat => M.base k).
 pose (env := hs_extend (M.model k) (M.ordinal_element k i fit) rho).
 apply (proj1 (hsn_numeral_template_denote (M.model k) classic i env)).
 change (hs_formula_denote (M.model k) env (numeral i)).
 exact (M.numeral_witness k i fit rho).
Qed.


Lemma same_matrix v :
 EAInterpretation.predicate_arithmetic_denote (fun i=>N.of_nat (v i)) HWFormulaC.encoded_A <->
 E.holds v (E.embed C.A).
Proof. exact (HWFormulaCodec.matrix_standard C.A (fun i=>i) 0 _ v (fun _=>eq_refl)). Qed.
Local Opaque HWFormulaC.encoded_A.

Theorem rejects_target (classic : h_classical) p w k
 (hp : p <= k) (hw : w <= k) (accepted : accepts p w) rho :
 ~ hs_formula_denote (M.model k) rho target.
Proof.
 pose (M0 := M.model k). pose (hm := M.base_model k).
 pose (z := M.ordinal_element k 0 (Nat.le_0_l k)).
 pose (a := M.ordinal_element k p hp). pose (b := M.ordinal_element k w hw).
 pose (base := fun _ : nat => z).

 assert (closed : Syntax.scoped 0 target = true).
 { exact (full_nat_translation_scoped 0 0 HWFormulaC.encoded_C HWFormulaC.encoded_A_scoped). }
 assert (same : hs_formula_denote M0 rho target <-> hs_formula_denote M0 base target).
 { apply (hfm_h_ext_scoped M0 target 0 rho base closed);intros i impossible;inversion impossible. }
 intro h. pose proof (proj1 same h) as original.
 pose proof (proj1 (hsd_nat_translation_denote M0 classic hm HWFormulaC.encoded_C base) original) as positive.
 pose (na := hsn_numeral_natural M0 classic hm p a (@ordinal_name k classic p hp)).
 pose (nb := hsn_numeral_natural M0 classic hm w b (@ordinal_name k classic w hw)).
 specialize (positive a na b nb).
 pose (v := E.extend w (E.extend p (fun _=>0))).
 pose (sigma := fun i => N.of_nat (v i)).
 pose (env := hs_extend M0 b (hs_extend M0 a base)).
 destruct (proj1 (delta0b_correct _ _) HWFormulaC.encoded_A_delta0) as [language bounded].
 assert (named : forall i, hsn_numeral M0 (N.to_nat (sigma i)) (env i)).
 { intros [|[|i]];unfold sigma;rewrite Nat2N.id.
   - exact (@ordinal_name k classic w hw).
   - exact (@ordinal_name k classic p hp).
   - exact (@ordinal_name k classic 0 (Nat.le_0_l k)). }
 apply positive. apply (proj2 (hsd_bounded_correspondence M0 classic hm
   (hn_full_nat_add_laws classic) (hn_full_nat_mul_laws classic) (hn_full_nat_exp_laws classic)
   HWFormulaC.encoded_A bounded language env sigma named)).
 exact (proj2 (same_matrix v) accepted).
Qed.
Print Assumptions rejects_target.
