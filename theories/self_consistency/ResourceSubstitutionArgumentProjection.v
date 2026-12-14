(** Actual output/suffix computation by folding the selected-list traversal.
    The output index is not returned as an implementation shortcut. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSourceLiftBinary ResourceSubstitutionArguments
  ResourceSubstitutionNativeSelectedConsumers.
Import ListNotations.
Module ResourceSubstitutionArgumentProjection.
Import CommonCodes Core Structural ResourceSubstitutionArguments.ResourceSubstitutionArguments.

Definition endpoints := indices++[(7,Arguments(NVar 0)(NVar 1)(NVar 2)
  (NVar 3)(NVar 4)(NVar 5)(NVar 6))].
Definition padded_data := nArrow(NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.unit5)C.
Definition padding := [(82,NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.unit5)].
Definition extract_type := close(npis endpoints C)eq_refl.
Definition nil_method (output:bool) := nlams(nil_args++padding)(if output then Nil else NVar 32).
Definition child_output := napps(NClosed
  (ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.extract
    ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field))
  (map NVar[30;31;32;34;35;36;37;50]).
Definition tail_output := NApp(NVar 51)
  (NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.star5).
Definition cons_method (output:bool) := nlams(cons_codes++[(50,child);(51,padded_data);(52,logs)]++padding)
  (if output then Cons child_output tail_output else tail_output).
Definition extract (output:bool) := close(nlams endpoints
  (NApp(napps(NVar 7)[nlams indices padded_data;nil_method output;cons_method output])
    (NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.star5)))
  (ltac:(destruct output;reflexivity)).
Theorem extract_type_sorted : Typed ε extract_type(𝓤 13).
Proof. RkCheck.certify_with 4096. Qed.
Theorem extract_typed output : Typed ε(extract output)extract_type.
Proof. destruct output;RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionArgumentProjection.
Print Assumptions ResourceSubstitutionArgumentProjection.extract_type_sorted.
Print Assumptions ResourceSubstitutionArgumentProjection.extract_typed.
