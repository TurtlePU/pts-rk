(** Numerical calibration of the seven ordinary EA atoms, the fifteen H
    laws and the scalar comparison at one fixed margin. *)
From Stdlib Require Import NArith.NArith.
From Hw Require Import Theories Syntax Hilbert ProofCode HSetSemantics.
From Pi1Limits Require RelativeSumLocal ZeroMarginLaws ZeroMarginChecked ZeroMarginCalibration
 CalibratedForward SumArithmeticSeed.
Unset Implicit Arguments.

Definition word T p:=exists w:N,check_code_for T p w=true.
Lemma deduction T p:word T p <-> Provable T p.
Proof. split;[intros[w ok];exact(@code_checker_sound T p w ok)|apply code_checker_complete]. Qed.
Record inputs:Prop:={
 scalar:CalibratedForward.seed;
 ea_atoms:forall op,word TEA(SumArithmeticSeed.formula_at op);
 h_local:forall slot,word TH(ZeroMarginChecked.sentence slot)
}.
Lemma recurrences (bills:inputs):ZeroMarginLaws.certificate.
Proof. intro c;exact(proj1(deduction TH _) (h_local bills(ZeroMarginChecked.arithmetic c))). Qed.
Lemma sum_rules (bills:inputs):RelativeSumLocal.certificate.
Proof.
 constructor.
 - intro o;exact(proj1(deduction TH _)(h_local bills(ZeroMarginChecked.atomic o))).
 - exact(proj1(deduction TH _)(h_local bills ZeroMarginChecked.subpairs)).
 - exact(proj1(deduction TH _)(h_local bills ZeroMarginChecked.covering)).
Qed.

Theorem inputs_exist (classic:h_classical):inputs.
Proof.
 destruct(ZeroMarginCalibration.fixed classic)as[arithmetic sums].
 constructor.
 - exact(CalibratedForward.seed_exists classic).
 - intro op;exact(proj2(deduction TEA _)(SumArithmeticSeed.classical_proofs classic op)).
 - intros[c|op| |];apply(proj2(deduction TH _));
   [exact(arithmetic c)|exact(RelativeSumLocal.atomic sums op)|
    exact(RelativeSumLocal.subset sums)|exact(RelativeSumLocal.cover sums)].
Qed.
Print Assumptions inputs_exist.
