(** A checked partial repair: open a LOWER result algebra before folding.
    The low graph has the same rules and successor inputs, but motive U6.
    This constructs a lower observer, not same-interface prefix closure. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import ResourceSourceLiftBinary
 PositiveNormalizationNativeTower SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationNativeTowerLowering.
Import CommonCodes Core ResourceSourceLiftBinary.ResourceSourceLiftBinary
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower.
Definition low_predicate := nArrow C(nArrow C(NSort 6)).
Definition low_fields :=[(800,low_predicate);(801,low_predicate)]++
 map(fun r=>(method r,npis(args(NVar 800)(NVar 801)r)
   (conclusion(NVar 800)(NVar 801)r)))rules.
Definition low_graph k :=close(nlams[(0,C);(1,C)]
 (npis low_fields(napps(NVar(pname k))[NVar 0;NVar 1])))
 (ltac:(destruct k;reflexivity)).
Theorem low_graph_sorted k:Typed ε(low_graph k)graph_type.
Proof. destruct k;RkCheck.certify_with 4096. Qed.
Definition padded_predicate p := nlams[(10,C);(11,C)]
 (nArrow(NClosed unit7)(napps p[NVar 10;NVar 11])).
Definition lower_case r:=nlams
 (args(padded_predicate(NVar 800))(padded_predicate(NVar 801))r++[(19,NClosed unit7)])
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
  if recursive i then NApp(NVar i)(NVar 19)else NVar i)
  (args(padded_predicate(NVar 800))(padded_predicate(NVar 801))r))).
Definition lower_type k:=close(npis
 [(0,C);(1,C);(2,napps(NClosed(graph k))[NVar 0;NVar 1])]
 (napps(NClosed(low_graph k))[NVar 0;NVar 1]))
 (ltac:(destruct k;reflexivity)).
Definition lower k:=close(nlams
 ([(0,C);(1,C);(2,napps(NClosed(graph k))[NVar 0;NVar 1])]++low_fields)
 (NApp(napps(NVar 2)
 ([padded_predicate(NVar 800);padded_predicate(NVar 801)]++map lower_case rules))
 (NClosed star7)))(ltac:(destruct k;reflexivity)).
Theorem lower_type_sorted k:Typed ε(lower_type k)(𝓤 11).
Proof. destruct k;RkCheck.certify_with 8192. Qed.
Theorem lower_typed k:Typed ε(lower k)(lower_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(lower k)ε(lower_type k)11);
 [constructor|exact(lower_type_sorted k)|].
 destruct k;vm_compute;reflexivity.
Qed.
End PositiveNormalizationNativeTowerLowering.
Print Assumptions PositiveNormalizationNativeTowerLowering.low_graph_sorted.
Print Assumptions PositiveNormalizationNativeTowerLowering.lower_type_sorted.
Print Assumptions PositiveNormalizationNativeTowerLowering.lower_typed.
