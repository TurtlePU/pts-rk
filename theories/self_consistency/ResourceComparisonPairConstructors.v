(** C1-indexed execution of the actual old-carrier comparison program.
    Generation guards classify atom heads; they never assert an answer.
    Trace constructors retain the concrete Zip witness and Boolean operation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  InternalCodeComparison InternalExecutionGraph GuardedTables
  BranchingCarrier BranchingCarrierValidity LowValidityRankPilot ResourceCarrierBridge.
Import ListNotations.
From PTSrk.SelfConsistency Require Import ResourceComparisonOperations
 ResourceComparisonConstructorTypes SortedLambdaCheck.
Module ResourceComparisonPairConstructors.
Import CommonCodes Core Structural ResourceComparisonOperations.ResourceComparisonOperations.
Definition pair_trace_args := pair_args++
 [(209,Trace(NVar 201)(NVar 203)(NVar 205)(NVar 207));
  (210,Trace(NVar 202)(NVar 204)(NVar 206)(NVar 208))].
Definition pair_trace_type := close(npis pair_trace_args
 (Trace(BC.Node(NVar 201)(NVar 202))(BC.Node(NVar 203)(NVar 204))
  (PairZip(NVar 201)(NVar 202)(NVar 203)(NVar 204)(NVar 205)(NVar 206))
  (And(NVar 207)(NVar 208))))eq_refl.
Definition pair_trace := close(nlams(pair_trace_args++fields)
 (napps(NVar 500)(map NVar[201;202;203;204;205;206;207;208]++
  [use_trace(NVar 209);use_trace(NVar 210)])))eq_refl.
Theorem pair_trace_typed : Typed ε pair_trace pair_trace_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 1024 pair_trace
  ε pair_trace_type 9);[constructor|exact ResourceComparisonConstructorTypes.ResourceComparisonConstructorTypes.pair_sorted|].
 vm_compute;reflexivity.
Qed.
End ResourceComparisonPairConstructors.
Print Assumptions ResourceComparisonPairConstructors.pair_trace_typed.
