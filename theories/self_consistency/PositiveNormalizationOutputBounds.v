(** First separation of returned data from accumulated execution resources.
    The stage-one application output is polynomial in its two certificate
    inputs, despite the much larger coarse history majorant. This does not
    bound terms, histories, native witnesses, or arithmetic-domain admission. *)
From Stdlib Require Import Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds.

Module PositiveNormalizationOutputBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.

Theorem application_one_certificate_bound df : forall n (f u : Term nat n) du out,
  apply_at 1 n df f u du = Some out ->
  code_size(encodeN out) <= 4*code_size(encodeN df)*code_size(encodeN du).
Proof.
  change(forall n (f u : Term nat n) du out,
    app_with(substitute_at 0)df f u du=Some out ->
    code_size(encodeN out)<=4*code_size(encodeN df)*code_size(encodeN du)).
  induction df as[a|da IHa db IHb|w q IHq];intros n f u du out H;
    cbn[app_with]in H.
  - inversion H;subst.
    pose proof(code_size_positive(encodeN du)).
    cbn[encodeN encodeA code_size];nia.
  - destruct f;try discriminate.
    destruct(substitute_at 0 0 n db f2 u du)as[d|]eqn:E;
      cbn[option_map]in H;try discriminate;inversion H;subst.
    pose proof(substitute_zero_certificate_bound 0 n db f2 u du d E).
    pose proof(code_size_positive(encodeN du)).
    cbn[encodeN encodeW code_size];nia.
  - destruct(witness_target f w)as[g|]eqn:E;try discriminate.
    destruct(app_with(substitute_at 0)q g u du)as[d|]eqn:ED;
      cbn[option_map]in H;try discriminate;inversion H;subst.
    specialize(IHq n g u du d ED).
    pose proof(code_size_positive(encodeN du)).
    cbn[encodeN encodeW code_size];nia.
Qed.

Corollary application_one_result_bound n df (f u : Term nat n) du :
  result_size normal_size (apply_at 1 n df f u du) <=
  4*code_size(encodeN df)*code_size(encodeN du).
Proof.
  destruct(apply_at 1 n df f u du)as[out|]eqn:E;
    cbn[result_size normal_size];[now apply(application_one_certificate_bound df n f u du out)|lia].
Qed.

End PositiveNormalizationOutputBounds.
Print Assumptions PositiveNormalizationOutputBounds.application_one_certificate_bound.
Print Assumptions PositiveNormalizationOutputBounds.application_one_result_bound.
