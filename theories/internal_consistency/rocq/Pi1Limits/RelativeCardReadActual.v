(** The actual Hw Hilbert tower proofs discharge the domain tests. The
    remaining model property concerns three fixed H templates alone. *)
From Hw Require Import Theories Syntax Hilbert EAInterpretation FullNATInterpretation
 HSetoidSemantics HFiniteMarginSemantics.
From CutTransfer Require Transfer.
From Pi1Limits Require RelativeDomain RelativeMatrix RelativeRecovery RelativeCardSourceActual
 RelativeCardReadSingle.
Unset Implicit Arguments.

Theorem matrix B M (hm:RelativeRecovery.laws B M)
 (graphs:RelativeCardReadSingle.canonical_graphs B M) k p
 (wf:formula_wf TPred p=true)(sc:scoped k p=true)(bd:bounded p)(pos:0<k)
 (pr:Provable TEA(ea_superexp_translation(hfm_prefix k p))) v :
 (forall i,i<k->forall n,RelativeDomain.margin B M n(v i)) ->
 RelativeRecovery.interpret B M v(RelativeMatrix.matrix p).
Proof.
 exact(RelativeCardReadSingle.from_hilbert B M hm RelativeCardSourceActual.tower_certificates
   k p wf sc bd pos pr graphs v).
Qed.

Theorem forward (graphs:RelativeCardReadSingle.uniform_graphs) phi
 (accepted:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_superexp_translation phi)):
 exists n,Provable TH(full_nat_translation n phi).
Proof. exact(RelativeCardReadSingle.forward RelativeCardSourceActual.tower_certificates graphs phi accepted source). Qed.
Definition family (graphs:RelativeCardReadSingle.uniform_graphs) phi
 (accepted:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_superexp_translation phi)):
 {n:nat & Transfer.family(full_nat_translation n phi)} :=
 RelativeCardReadSingle.family RelativeCardSourceActual.tower_certificates graphs phi accepted source.

Print Assumptions matrix.
Print Assumptions forward.
Print Assumptions family.
