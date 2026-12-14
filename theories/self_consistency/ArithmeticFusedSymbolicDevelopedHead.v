(** A single actual superdevelopment at the selected source firing
    preserves a path to the exposed product. Both component reductions
    and their share of the original readback script remain available. *)
From PTSrk.SelfConsistency Require Import ArithmeticGuardedHeadStorePath ArithmeticGuardedWeakStripClock ArithmeticGuardedWeakStripBranches
 ArithmeticFusedSymbolicHeadBetaRule ArithmeticGuardedWeakStripFunction ArithmeticFusedSymbolicResidualProduct.
Module ArithmeticFusedSymbolicDevelopedHead.
Definition single : ArithmeticGuardedHeadStorePath.single :=
 ArithmeticGuardedWeakStripClock.single
  (ArithmeticGuardedWeakStripBranches.dispatch ArithmeticFusedSymbolicHeadBetaRule.rule ArithmeticGuardedWeakStripFunction.rule).
Definition through_path := ArithmeticGuardedHeadStorePath.transport single.
Definition at_firing := ArithmeticFusedSymbolicResidualProduct.at_firing single.
End ArithmeticFusedSymbolicDevelopedHead.
Print Assumptions ArithmeticFusedSymbolicDevelopedHead.single.
Print Assumptions ArithmeticFusedSymbolicDevelopedHead.through_path.
Print Assumptions ArithmeticFusedSymbolicDevelopedHead.at_firing.
