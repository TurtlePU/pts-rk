(** Consumers of the independent selected-variable clause. All seven indexed
    raw values have generated outputs. Payload projection is an actual padded
    fold, whose constructor beta law preserves the opaque replacement/suffix. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSourceLiftBinary ResourceSubstitutionNativeSelected.
Import ListNotations.
Module ResourceSubstitutionNativeSelectedConsumers.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSubstitutionNativeSelected.ResourceSubstitutionNativeSelected.

Inductive field := cutoff_field | source_field | proof_field | stream_field
 | output_field | used_field | rest_field.
Definition field_index f := match f with
 |cutoff_field=>0|source_field=>1|proof_field=>2|stream_field=>3
 |output_field=>4|used_field=>5|rest_field=>6 end.
Definition field_value f := nth(field_index f)outputs Nil.
Definition GNode x y gx gy := napps(NVar 205)[x;y;gx;gy].
Definition GAtom t := NVar(300+InternalCarrier.InternalCarrier.tag_number t).
Definition GCons x xs gx gxs := GNode(NClosed(atom GExtend))(Node x xs)
  (GAtom GExtend)(GNode x xs gx gxs).
Definition GCutoff := use_guard(napps(NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_generation)
  [NVar 10;NVar 20]).
Definition generation_body f := match f with
 |cutoff_field=>GCutoff
 |source_field=>GNode(NClosed(atom TVar))(NVar 10)(GAtom TVar)GCutoff
 |proof_field=>GNode(NClosed(atom CVar))(NVar 11)(GAtom CVar)(use_guard(NVar 21))
 |stream_field=>GCons(NVar 12)(NVar 13)(use_guard(NVar 22))(use_guard(NVar 23))
 |output_field=>use_guard(NVar 22)
 |used_field=>GCons(Node(NVar 11)(NVar 12))Nil
   (GNode(NVar 11)(NVar 12)(use_guard(NVar 21))(use_guard(NVar 22)))(GAtom GEmpty)
 |rest_field=>use_guard(NVar 23) end.
Definition constructor_generation_type f := close(npis args(G(field_value f)))
  (ltac:(destruct f;reflexivity)).
Definition constructor_generation f := close(nlams(args++gen_fields)(generation_body f))
  (ltac:(destruct f;reflexivity)).
Theorem constructor_generation_type_sorted f : Typed ε(constructor_generation_type f)(𝓤 9).
Proof. destruct f;RkCheck.certify_with 2048. Qed.
Theorem constructor_generation_typed f : Typed ε(constructor_generation f)(constructor_generation_type f).
Proof. destruct f;RkCheck.certify_with 4096. Qed.

Definition endpoints := indices++[(7,Selected(NVar 0)(NVar 1)(NVar 2)
  (NVar 3)(NVar 4)(NVar 5)(NVar 6))].
Definition generation_type f := close(npis endpoints(G(NVar(field_index f))))
  (ltac:(destruct f;reflexivity)).
Definition generation f := close(nlams endpoints(napps(NVar 7)
  [nlams indices(G(NVar(field_index f)));NClosed(constructor_generation f)]))
  (ltac:(destruct f;reflexivity)).
Theorem generation_type_sorted f : Typed ε(generation_type f)(𝓤 11).
Proof. destruct f;RkCheck.certify_with 2048. Qed.
Theorem generation_typed f : Typed ε(generation f)(generation_type f).
Proof. destruct f;RkCheck.certify_with 4096. Qed.

Definition padded_data := nArrow(NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.unit5)C.
Definition extract_type := close(npis endpoints C)eq_refl.
Definition extract f := close(nlams endpoints
 (NApp(napps(NVar 7)[nlams indices padded_data;
   nlams(args++[(82,NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.unit5)])(field_value f)])
  (NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.star5)))
  (ltac:(destruct f;reflexivity)).
Theorem extract_type_sorted : Typed ε extract_type(𝓤 11).
Proof. RkCheck.certify_with 2048. Qed.
Theorem extract_typed f : Typed ε(extract f)extract_type.
Proof. destruct f;RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionNativeSelectedConsumers.
Print Assumptions ResourceSubstitutionNativeSelectedConsumers.constructor_generation_typed.
Print Assumptions ResourceSubstitutionNativeSelectedConsumers.generation_type_sorted.
Print Assumptions ResourceSubstitutionNativeSelectedConsumers.generation_typed.
Print Assumptions ResourceSubstitutionNativeSelectedConsumers.extract_typed.
