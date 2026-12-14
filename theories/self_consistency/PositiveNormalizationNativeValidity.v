(** Every native positive-check trace computes a canonical Boolean answer,
    including the rejecting trace. The fold derives its guard from the trace;
    neither Boolean canonicality nor truth is stored in a trace constructor.
    The padded motive has exact rank four; Holds itself stays at rank one. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import PositiveNormalizationNativeTrace
  BranchingCarrierValidity LowValidityRankPilot SortedLambdaCheck.
Import ListNotations.

Module PositiveNormalizationNativeValidity.
Import CommonCodes Core PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.

Definition answer_index k := match k with KN|KA=>2|KW=>3 end.
Definition Can b := GuardedTables.GuardedTables.Can 2 b.
Definition Holds b := BranchingCarrier.BranchingCarrier.Holds b.
Definition padded b := nArrow(NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)(Can b).
Definition motive k := nlams(indices k)(padded(NVar(answer_index k))).
Definition invoke h := NApp h(NVar 80).
Definition join_guard x hx y hy := napps
  (NClosed BranchingCarrierValidity.BranchingCarrierValidity.and_guard)[x;hx;y;hy].
Definition case_body r := match r with
 |n_atomic|w_function=>invoke(NVar 40)
 |n_lambda|n_expand|a_product|a_application=>
   join_guard(NVar 14)(invoke(NVar 40))(NVar 15)(invoke(NVar 41))
 |w_beta=>join_guard(NVar 16)(invoke(NVar 40))(NVar 17)(invoke(NVar 41))
 |a_sort|a_variable=>NClosed(GuardedTables.GuardedTables.canonical 2 true)
 |a_sort_variable_mismatch=>NClosed(GuardedTables.GuardedTables.canonical 2 false)
 end.
Definition guard_case r := nlams
 (args_from (NClosed ResourceSourceSubstitution.ResourceSourceSubstitution.substitution)
   (motive KN)(motive KA)(motive KW)r ++
  [(80,NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)])(case_body r).
Definition trace_args k := indices k ++
 [(4,napps(NClosed(trace k))(map(fun it=>NVar(fst it))(indices k)))].
Definition guard_type k := close(npis(trace_args k)(Can(NVar(answer_index k))))
 (ltac:(destruct k;reflexivity)).
Definition guard k := close(nlams(trace_args k)
 (NApp(napps(NVar 4)([motive KN;motive KA;motive KW]++map guard_case rules))
   (NClosed LowValidityRankPilot.LowValidityRankPilot.star3)))
 (ltac:(destruct k;reflexivity)).

Theorem guard_type_sorted k : Typed ε(guard_type k)(𝓤 17).
Proof. destruct k;RkCheck.certify_with 8192. Qed.
Theorem guard_typed k : Typed ε(guard k)(guard_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
   16384(guard k)ε(guard_type k)17);
   [constructor|exact(guard_type_sorted k)|].
 destruct k;vm_compute;reflexivity.
Qed.

End PositiveNormalizationNativeValidity.
Print Assumptions PositiveNormalizationNativeValidity.guard_type_sorted.
Print Assumptions PositiveNormalizationNativeValidity.guard_typed.
