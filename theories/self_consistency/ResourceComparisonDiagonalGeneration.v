(** Open the output Gen4 algebra before eliminating the independent diagonal
    traversal.  Gen4 itself is never the source elimination motive. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonDiagonal
  NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceComparisonDiagonalGeneration.
Import CommonCodes Core Structural.
Import ResourceComparisonOperations.ResourceComparisonOperations.
Import ResourceComparisonDiagonal.ResourceComparisonDiagonal.
Definition consumer_args := diagonal_indices++[(5,Diagonal(NVar 0)(NVar 2))].
Definition generation_type := close(npis consumer_args(BC.G(NVar 0)))eq_refl.
Definition generation_motive := nlams[(601,C);(603,Zip(NVar 601)(NVar 601))]
  (NApp(NVar 200)(NVar 601)).
Definition generation_pair := nlams(diagonal_pair_data++
  [(605,NApp(NVar 200)(NVar 601));(606,NApp(NVar 200)(NVar 602))])
  (napps(NVar 205)[NVar 601;NVar 602;NVar 605;NVar 606]).
Definition generation := close(nlams(consumer_args++BC.gen_fields)
  (napps(NVar 5)([generation_motive]++
    map(fun t=>NVar(300+IC.tag_number t))IC.tags++[generation_pair])))eq_refl.
Definition type_template d := npis(diagonal_indices++[(5,napps d[NVar 0;NVar 2])])
  (BC.G(NVar 0)).
Definition open_type : Term nat 1 :=
  match assemble(type_template(NVar 90))[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & diagonal_type)open_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem generation_type_sorted : Typed ε generation_type(𝓤 7).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
   (type_template(NVar 90))90 diagonal diagonal_type open_type(𝓤 7));
   [reflexivity|reflexivity|exact diagonal_sorted|exact open_type_sorted].
Qed.
Theorem generation_typed : Typed ε generation generation_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096
   generation ε generation_type 7);
   [constructor|exact generation_type_sorted|].
 vm_compute;reflexivity.
Qed.
End ResourceComparisonDiagonalGeneration.
Print Assumptions ResourceComparisonDiagonalGeneration.generation_typed.
