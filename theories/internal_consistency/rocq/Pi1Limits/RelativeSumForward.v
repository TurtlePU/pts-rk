(** The fixed calibrations are independent of the source proof. Numerical
    acceptance uses the original EA and H proof-code checkers. *)
From Stdlib Require Import NArith.NArith.
From Hw Require Import Theories Syntax Hilbert ProofCode HSetSemantics EAInterpretation FullNATInterpretation.
From CutTransfer Require Transfer.
From Pi1Limits Require RelativeCardReadSingle RelativeSumDeep RelativeSumFinal RelativeSumLocal
 ZeroMarginLaws ZeroMarginChecked ZeroMarginCalibration CalibratedForward GraphInstall
 SumArithmeticSeed SumArithmeticRead DirectNumbers RelativeSumWords.
Unset Implicit Arguments.

Definition installed (graphs:RelativeCardReadSingle.uniform_graphs)(seed:SumArithmeticSeed.proofs):
 RelativeSumDeep.uniform :=
 fun B M hm l r cl cr empty one apart=>SumArithmeticRead.agreement B M hm l r cl cr apart
      (graphs B M hm l r cl cr empty one apart)seed.

Theorem forward (graphs:RelativeCardReadSingle.uniform_graphs)(seed:SumArithmeticSeed.proofs)
 (arithmetic:ZeroMarginLaws.certificate)(sums:RelativeSumLocal.certificate) phi
 (ok:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_double_superexp_translation phi)):
 Provable TH(full_nat_translation 0 phi).
Proof. exact(RelativeSumFinal.forward (installed graphs seed) arithmetic sums phi ok source). Qed.

Definition family (graphs:RelativeCardReadSingle.uniform_graphs)(seed:SumArithmeticSeed.proofs)
 (arithmetic:ZeroMarginLaws.certificate)(sums:RelativeSumLocal.certificate) phi
 (ok:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_double_superexp_translation phi)):
 Transfer.family(full_nat_translation 0 phi):=
 RelativeSumFinal.family (installed graphs seed) arithmetic sums phi ok source.

Definition inputs := RelativeSumWords.inputs.
Definition calibrated (bills:inputs):DirectNumbers.produces true :=
 fun phi ok source=>existT _ 0%nat
  (family (GraphInstall.uniform(proj1 CalibratedForward.exact_seed(RelativeSumWords.scalar bills)))
     (fun op=>proj1(RelativeSumWords.deduction TEA _)(RelativeSumWords.ea_atoms bills op))
     (RelativeSumWords.recurrences bills)(RelativeSumWords.sum_rules bills) phi ok source).
Theorem numerical (bills:inputs):DirectNumbers.total true.
Proof. exact(DirectNumbers.from_compiler true(calibrated bills)). Qed.

Definition inputs_exist := RelativeSumWords.inputs_exist.
Print Assumptions numerical.
