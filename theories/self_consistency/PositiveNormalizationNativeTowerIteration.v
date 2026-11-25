(** A supplied graph is an iteration resource. Both motives are the same
    endomorphism type X -> X, for X : U7, hence have exactly rank U8.
    No graph reconstruction, tower totality or source-success premise. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import ResourceSourceLiftBinary
 PositiveNormalizationNativeTower SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationNativeTowerIteration.
Import CommonCodes Core ResourceSourceLiftBinary.ResourceSourceLiftBinary
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower.

Definition action_motive := nlams[(10,C);(11,C)](nArrow(NVar 900)(NVar 900)).
Definition action_case r := nlams(args action_motive action_motive r)
 (match r with
 |power_zero => NVar 901
 |power_step => NLam 902(NVar 900)(NApp(NVar 40)(NApp(NVar 40)(NVar 902)))
 |tower_zero => NLam 902(NVar 900)(NApp(NVar 901)(NApp(NVar 901)(NVar 902)))
 |tower_step => NVar 41
 end).
Definition iteration_args k := [(900,NSort 7);(901,nArrow(NVar 900)(NVar 900));
 (0,C);(1,C);(2,napps(NClosed(graph k))[NVar 0;NVar 1]);(902,NVar 900)].
Definition iteration_type k:=close(npis(iteration_args k)(NVar 900))
 (ltac:(destruct k;reflexivity)).
Definition iteration k:=close(nlams(iteration_args k)
 (NApp(napps(NVar 2)([action_motive;action_motive]++map action_case rules))(NVar 902)))
 (ltac:(destruct k;reflexivity)).
Theorem iteration_type_sorted k:Typed ε(iteration_type k)(𝓤 11).
Proof. destruct k;RkCheck.certify_with 8192. Qed.
Theorem iteration_typed k:Typed ε(iteration k)(iteration_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(iteration k)ε(iteration_type k)11);
 [constructor|exact(iteration_type_sorted k)|].
 destruct k;vm_compute;reflexivity.
Qed.
End PositiveNormalizationNativeTowerIteration.
Print Assumptions PositiveNormalizationNativeTowerIteration.iteration_type_sorted.
Print Assumptions PositiveNormalizationNativeTowerIteration.iteration_typed.
