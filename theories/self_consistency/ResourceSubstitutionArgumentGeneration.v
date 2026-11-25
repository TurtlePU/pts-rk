(** Generation is derived from the actual selected visits, recursive list
    traversal and independent append; no generated result is a driver field. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSubstitutionLists ResourceSubstitutionArguments
  ResourceSubstitutionNativeSelectedConsumers.
Import ListNotations.
Module ResourceSubstitutionArgumentGeneration.
Import CommonCodes Core Structural ResourceSubstitutionArguments.ResourceSubstitutionArguments.
Import ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.

Definition endpoints := indices++[(7,Arguments(NVar 0)(NVar 1)(NVar 2)
  (NVar 3)(NVar 4)(NVar 5)(NVar 6))].
Definition generation_type f := close(npis endpoints(G(NVar(field_index f))))
  (ltac:(destruct f;reflexivity)).
Definition nil_method f := nlams nil_args(match f with
  |cutoff_field=>NVar 33|source_field=>NVar 34
  |stream_field|rest_field=>NVar 35
  | _=>NClosed(BranchingCarrier.BranchingCarrier.gen_atom GEmpty)end).
Definition child_generation f := napps(NClosed
  (ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.generation f))
  (map NVar[30;31;32;34;35;36;37;50]).
Definition tail_field f := nth(field_index f)
  (map NVar[30;31;33;37;38;39;40])Nil.
Definition cons_method f := nlams(cons_codes++[(50,child);
  (51,G(tail_field f));(52,logs)])(match f with
  |proof_field=>ResourceSubstitutionLists.ResourceSubstitutionLists.gen_cons
    (NVar 32)(NVar 33)(child_generation f)(NVar 51)
  |output_field=>ResourceSubstitutionLists.ResourceSubstitutionLists.gen_cons
    (NVar 35)(NVar 38)(child_generation f)(NVar 51)
  |used_field=>napps(NClosed(ResourceSubstitutionLists.ResourceSubstitutionLists.generation
    ResourceSubstitutionLists.ResourceSubstitutionLists.result))
    (map NVar[36;39;41;52])
  |rest_field=>NVar 51
  | _=>child_generation f end).
Definition generation f := close(nlams endpoints(napps(NVar 7)
  [nlams indices(G(NVar(field_index f)));nil_method f;cons_method f]))
  (ltac:(destruct f;reflexivity)).
Theorem generation_type_sorted f : Typed ε(generation_type f)(𝓤 13).
Proof. destruct f;RkCheck.certify_with 4096. Qed.
Theorem generation_typed f : Typed ε(generation f)(generation_type f).
Proof. destruct f;RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionArgumentGeneration.
Print Assumptions ResourceSubstitutionArgumentGeneration.generation_type_sorted.
Print Assumptions ResourceSubstitutionArgumentGeneration.generation_typed.
