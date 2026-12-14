(** Truth follows from the particular diagonal execution, not from Boolean
    canonicality.  The stronger one-way exact-rank-one transport starts at
    true and ends at the literal comparator application. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonDiagonal
  NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceComparisonDiagonalTruth.
Import CommonCodes Core Structural.
Import ResourceComparisonOperations.ResourceComparisonOperations.
Import ResourceComparisonDiagonal.ResourceComparisonDiagonal.
Definition args_from d := diagonal_indices++[(5,napps d[NVar 0;NVar 2])].
Definition truth_args := args_from(NClosed diagonal).
Definition observation x z := Same GT.T(Result x z).
Definition padded x z := nArrow(NClosed L.unit3)(observation x z).
Definition motive := nlams[(601,C);(603,Zip(NVar 601)(NVar 601))]
  (padded(NVar 601)(NVar 603)).
Definition atom_method := NLam 610(NClosed L.unit3)
  (NApp(NClosed EG.same_refl)GT.T).
Definition pair_method := nlams(diagonal_pair_data++
  [(605,padded(NVar 601)(NVar 603));(606,padded(NVar 602)(NVar 604));
   (610,NClosed L.unit3)])
  (napps(NClosed EG.same_and)[GT.T;GT.T;
    Result(NVar 601)(NVar 603);Result(NVar 602)(NVar 604);
    NApp(NVar 605)(NVar 610);NApp(NVar 606)(NVar 610)]).
Definition true_to_result := close(nlams truth_args
  (NApp(napps(NVar 5)([motive]++map(fun _=>atom_method)IC.tags++[pair_method]))
    (NClosed L.star3)))eq_refl.
Definition type_template d := npis(args_from d)(observation(NVar 0)(NVar 2)).
Definition true_to_result_type := close(type_template(NClosed diagonal))eq_refl.
Definition open_type : Term nat 1 :=
  match assemble(type_template(NVar 90))[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & diagonal_type)open_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem true_to_result_type_sorted : Typed ε true_to_result_type(𝓤 7).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
   (type_template(NVar 90))90 diagonal diagonal_type open_type(𝓤 7));
   [reflexivity|reflexivity|exact diagonal_sorted|exact open_type_sorted].
Qed.
Theorem true_to_result_typed : Typed ε true_to_result true_to_result_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096
   true_to_result ε true_to_result_type 7);
   [constructor|exact true_to_result_type_sorted|].
 vm_compute;reflexivity.
Qed.
End ResourceComparisonDiagonalTruth.
Print Assumptions ResourceComparisonDiagonalTruth.true_to_result_typed.
