(** Literal original-EA suppliers for the guard on sums of unequal
    natural coordinates in the relative cardinal model. *)
From Hw Require Import Theories Syntax Hilbert SuperexponentialCut EAInterpretation HSetoidSemantics.
From Hw.generated Require EAMM0CutSumProofsPart5.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardOrdinals RelativeCardSchemeTerms RelativeCardSchemeTruth
 RelativeCardSourceActual RelativeSumCone RelativeSumGuard.
Unset Implicit Arguments.

Definition sum_certificate : RelativeSumGuard.certificate :=
 @EAMM0CutSumProofsPart5.eamm_ea_deep_cut_sum (Var 0)(Var 1) eq_refl eq_refl.

Theorem guarded B M (hm:RelativeRecovery.laws B M) l r
 (cl:RelativeCardCore.core B M l)(cr:RelativeCardCore.core B M r)
 (apart:RelativeHLogic.eqv B M l r->B) a b c
 (na:RelativeCardOrdinals.natural_core B M a)(nb:RelativeCardOrdinals.natural_core B M b)
 (cc:RelativeCardCore.core B M c)(row:RelativeSumCone.represented B M l r a b c)
 v (vv:RelativeCardSchemeTerms.valid B M v)(here:v 0=c) :
 RelativeCardSchemeTruth.holds B M l r v (double_superexp_cut_formula (Var 0)).
Proof.
 exact(RelativeSumGuard.guarded B M hm l r cl cr apart RelativeCardSourceActual.tower_certificates
   sum_certificate a b c na nb cc row v vv here).
Qed.
Print Assumptions sum_certificate.
Print Assumptions guarded.
