(** Actual empty-arrow Zip operation on arbitrary native operands and Zip. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonArrow SortedLambdaCheck.
Import ListNotations.
Module ResourceComparisonArrowZip.
Import CommonCodes Core Structural.
Definition inputs := [(0,BranchingCarrier.BranchingCarrier.C);(1,BranchingCarrier.BranchingCarrier.C);
 (2,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 0)(NVar 1))].
Definition zip_type := close(npis inputs(ResourceComparisonOperations.ResourceComparisonOperations.Zip
 (ResourceComparisonArrow.ResourceComparisonArrow.EmptyArrow(NVar 0))
 (ResourceComparisonArrow.ResourceComparisonArrow.EmptyArrow(NVar 1))))eq_refl.
Definition zip := close(nlams inputs(ResourceComparisonArrow.ResourceComparisonArrow.wrapped_zip
 (NVar 0)(NVar 1)(NVar 2)))eq_refl.
Theorem zip_type_sorted : Typed ε zip_type(𝓤 5).
Proof. RkCheck.certify_with 2048. Qed.
Theorem zip_typed : Typed ε zip zip_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 2048 zip ε zip_type 5);
 [constructor|exact zip_type_sorted|].
 time vm_compute;reflexivity.
Qed.
End ResourceComparisonArrowZip.
Print Assumptions ResourceComparisonArrowZip.zip_type_sorted.
Print Assumptions ResourceComparisonArrowZip.zip_typed.

