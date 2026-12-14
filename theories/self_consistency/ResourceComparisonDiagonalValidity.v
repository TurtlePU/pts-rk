(** Apply the proved true-to-actual-result transport to the very same low
    truth predicate used by resource residual validity. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonDiagonal
  ResourceComparisonDiagonalTruth NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceComparisonDiagonalValidity.
Import CommonCodes Core Structural.
Import ResourceComparisonOperations.ResourceComparisonOperations.
Import ResourceComparisonDiagonal.ResourceComparisonDiagonal.
Definition args_from d := diagonal_indices++[(5,napps d[NVar 0;NVar 2])].
Definition validity_args := args_from(NClosed diagonal).
Definition finish_type := close(npis[(10,B);(11,Same GT.T(NVar 10))]
  (BC.Holds(NVar 10)))eq_refl.
Definition finish := close(nlams[(10,B);(11,Same GT.T(NVar 10))]
  (napps(NVar 11)[NLam 12 B(BC.Holds(NVar 12));NClosed top_proof]))eq_refl.
Theorem finish_typed : Typed ε finish finish_type.
Proof. RkCheck.certify_with 512. Qed.
Definition type_template d := npis(args_from d)(BC.Holds(Result(NVar 0)(NVar 2))).
Definition validity_type := close(type_template(NClosed diagonal))eq_refl.
Definition open_type : Term nat 1 :=
  match assemble(type_template(NVar 90))[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & diagonal_type)open_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem validity_type_sorted : Typed ε validity_type(𝓤 7).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
   (type_template(NVar 90))90 diagonal diagonal_type open_type(𝓤 7));
   [reflexivity|reflexivity|exact diagonal_sorted|exact open_type_sorted].
Qed.
Definition validity_template f := nlams validity_args
  (napps(NClosed finish)[Result(NVar 0)(NVar 2);
    napps f[NVar 0;NVar 2;NVar 5]]).
Definition validity := close(validity_template
  (NClosed ResourceComparisonDiagonalTruth.ResourceComparisonDiagonalTruth.true_to_result))eq_refl.
Definition open_validity : Term nat 1 :=
  match assemble(validity_template(NVar 90))[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_validity_typed :
  Typed(ε & ResourceComparisonDiagonalTruth.ResourceComparisonDiagonalTruth.true_to_result_type)
    open_validity(lift_closed validity_type).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 1024
   open_validity _ (lift_closed validity_type)7).
 - eapply wf_cons;[constructor|exact ResourceComparisonDiagonalTruth.ResourceComparisonDiagonalTruth.true_to_result_type_sorted].
 - exact(lift_closed_typed _ validity_type(𝓤 7)validity_type_sorted).
 - vm_compute;reflexivity.
Qed.
Theorem validity_typed : Typed ε validity validity_type.
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
   (validity_template(NVar 90))90
   ResourceComparisonDiagonalTruth.ResourceComparisonDiagonalTruth.true_to_result
   ResourceComparisonDiagonalTruth.ResourceComparisonDiagonalTruth.true_to_result_type
   open_validity validity_type);
   [reflexivity|reflexivity|exact ResourceComparisonDiagonalTruth.ResourceComparisonDiagonalTruth.true_to_result_typed|exact open_validity_typed].
Qed.
End ResourceComparisonDiagonalValidity.
Print Assumptions ResourceComparisonDiagonalValidity.validity_typed.
