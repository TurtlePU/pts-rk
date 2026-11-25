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
Module ResourceComparisonAtomConstructors.
Import CommonCodes Core Structural ResourceComparisonOperations.ResourceComparisonOperations.
Definition atom_trace_type t := close(npis atom_args
 (Trace(NClosed(BC.atom t))(NVar 201)(AtomZip t(NVar 201))(Test t(NVar 201))))
 (ltac:(destruct t;reflexivity)).
Definition atom_trace t := close(nlams(atom_args++fields)
 (napps(NVar(300+IC.tag_number t))[NVar 201;NVar 211]))
 (ltac:(destruct t;reflexivity)).
Theorem atom_trace_typed t : Typed ε(atom_trace t)(atom_trace_type t).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 1024(atom_trace t)
  ε(atom_trace_type t)8);[constructor|exact(ResourceComparisonConstructorTypes.ResourceComparisonConstructorTypes.atom_sorted t)|].
 destruct t;time(vm_compute;reflexivity).
Qed.
End ResourceComparisonAtomConstructors.
Print Assumptions ResourceComparisonAtomConstructors.atom_trace_typed.
