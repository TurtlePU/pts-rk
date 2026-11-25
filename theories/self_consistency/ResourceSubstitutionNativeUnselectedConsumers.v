(** Actual consumers of the independent unselected-variable clause.
    Index.Lift(k,j,i) supplies generation at the reversed source endpoints:
    i is the original source index and j is the resulting source index.
    Proofs and streams are recovered from constructor payloads, not returned
    from the family indices. No desired Analysis or Valid is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceSourceLiftBinary ResourceSourceLiftIndex ResourceSubstitutionNativeUnselected.
Import ListNotations.
Module ResourceSubstitutionNativeUnselectedConsumers.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
 ResourceSubstitutionNativeUnselected.ResourceSubstitutionNativeUnselected.

Inductive field := cutoff_field | source_input_field | source_output_field
 | proof_input_field | stream_field | proof_output_field | used_field | rest_field.
Definition field_index f := match f with
 | cutoff_field=>0 | source_input_field=>1 | source_output_field=>2
 | proof_input_field=>3 | stream_field=>4 | proof_output_field=>5
 | used_field=>6 | rest_field=>7 end.
Definition field_value f := nth(field_index f)outputs Nil.
Definition GNode x y gx gy := napps(NVar 205)[x;y;gx;gy].
Definition GAtom t := NVar(300+InternalCarrier.InternalCarrier.tag_number t).
Definition GIndex which := use_guard
 (napps(NClosed(ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation which))
  [NVar 10;NVar 12;NVar 11;NVar 20]).
Definition GProof := GNode(NClosed(atom CVar))(NVar 13)
 (GAtom CVar)(use_guard(NVar 21)).
Definition generation_body f := match f with
 | cutoff_field=>GIndex 0
 | source_input_field=>GNode(NClosed(atom TVar))(NVar 11)(GAtom TVar)(GIndex 2)
 | source_output_field=>GNode(NClosed(atom TVar))(NVar 12)(GAtom TVar)(GIndex 1)
 | proof_input_field=>GProof
 | stream_field=>use_guard(NVar 22)
 | proof_output_field=>GProof
 | used_field=>GAtom GEmpty
 | rest_field=>use_guard(NVar 22) end.
Definition constructor_generation_type f := close(npis args(G(field_value f)))
 (ltac:(destruct f;reflexivity)).
Definition constructor_generation f := close(nlams(args++gen_fields)(generation_body f))
 (ltac:(destruct f;reflexivity)).
Theorem constructor_generation_type_sorted f :
 Typed ε(constructor_generation_type f)(𝓤 11).
Proof. destruct f;RkCheck.certify_with 4096. Qed.
Theorem constructor_generation_typed f :
 Typed ε(constructor_generation f)(constructor_generation_type f).
Proof. destruct f;RkCheck.certify_with 4096. Qed.

Definition endpoints := indices++[(8,Unselected(NVar 0)(NVar 1)(NVar 2)
 (NVar 3)(NVar 4)(NVar 5)(NVar 6)(NVar 7))].
Definition generation_type f := close(npis endpoints(G(NVar(field_index f))))
 (ltac:(destruct f;reflexivity)).
Definition generation f := close(nlams endpoints(napps(NVar 8)
 [nlams indices(G(NVar(field_index f)));NClosed(constructor_generation f)]))
 (ltac:(destruct f;reflexivity)).
Theorem generation_type_sorted f : Typed ε(generation_type f)(𝓤 13).
Proof. destruct f;RkCheck.certify_with 4096. Qed.
Theorem generation_typed f : Typed ε(generation f)(generation_type f).
Proof. destruct f;RkCheck.certify_with 4096. Qed.

Definition padded_data := nArrow
 (NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.unit5)C.
Definition extract_type := close(npis endpoints C)eq_refl.
Definition extract f := close(nlams endpoints
 (NApp(napps(NVar 8)[nlams indices padded_data;
  nlams(args++[(82,NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.unit5)])
    (field_value f)])
  (NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.star5)))
 (ltac:(destruct f;reflexivity)).
Theorem extract_type_sorted : Typed ε extract_type(𝓤 13).
Proof. RkCheck.certify_with 4096. Qed.
Theorem extract_typed f : Typed ε(extract f)extract_type.
Proof. destruct f;RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionNativeUnselectedConsumers.
Print Assumptions ResourceSubstitutionNativeUnselectedConsumers.constructor_generation_type_sorted.
Print Assumptions ResourceSubstitutionNativeUnselectedConsumers.constructor_generation_typed.
Print Assumptions ResourceSubstitutionNativeUnselectedConsumers.generation_type_sorted.
Print Assumptions ResourceSubstitutionNativeUnselectedConsumers.generation_typed.
Print Assumptions ResourceSubstitutionNativeUnselectedConsumers.extract_type_sorted.
Print Assumptions ResourceSubstitutionNativeUnselectedConsumers.extract_typed.
