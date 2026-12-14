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
Module ResourceComparisonPairAtomConstructors.
Import CommonCodes Core Structural ResourceComparisonOperations.ResourceComparisonOperations.
Definition pair_atom_trace_type t := close(npis pair_atom_args
 (Trace(BC.Node(NVar 201)(NVar 202))(NClosed(BC.atom t))
  (PairAtomZip t(NVar 201)(NVar 202))GT.F)) (ltac:(destruct t;reflexivity)).
Definition pair_atom_trace t := close(nlams(pair_atom_args++fields)
 (napps(NVar(400+IC.tag_number t))[NVar 201;NVar 202]))
 (ltac:(destruct t;reflexivity)).
Theorem pair_atom_trace_typed t : Typed ε(pair_atom_trace t)(pair_atom_trace_type t).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 1024(pair_atom_trace t)
  ε(pair_atom_trace_type t)8);[constructor|exact(ResourceComparisonConstructorTypes.ResourceComparisonConstructorTypes.pair_atom_sorted t)|].
 destruct t;time(vm_compute;reflexivity).
Qed.
End ResourceComparisonPairAtomConstructors.
Print Assumptions ResourceComparisonPairAtomConstructors.pair_atom_trace_typed.
