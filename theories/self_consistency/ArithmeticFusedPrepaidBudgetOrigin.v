(** A strict variable-headed contraction constructs its outgoing augmented
    capture at the chosen table and at the full prepaid binder grade. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticTypedLiftFresh
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow ArithmeticFusedFutureSourceMemory
 ArithmeticFusedGradedFunding ArithmeticFusedGradedLookup ArithmeticFusedCapturedPrefix ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedCapturedSlotOriginCapture ArithmeticFusedCapturedSlotOriginReturn ArithmeticOffsetIdentityBudget
 ArithmeticFusedPrepaidBudgetInputs ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudget
 ArithmeticFusedPrepaidBudgetWindow ArithmeticFusedApplicationRange ArithmeticEquality.
Module ArithmeticFusedPrepaidBudgetOrigin.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Win:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Local Abbreviation seed:=ArithmeticFusedGradedFunding.seed.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation var:=(ArithmeticCheckerProgram.unary TVar).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Definition variable G O s v w Z e g a B arg T I fn X Y u
 (ready:C.ready G s v w Z) (model:derives G (conditions O))
 (identity:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (within:derives G (Le e (remaining v))) (bi:derives G (Le I (ArithmeticFusedApplicationRange.capacity s)))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (W.absolute O g) (depth v) (context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v)) (typed:derives G (typing (origin s) (arity v) (domain v) (var a) B))
 (head:derives G (lambda fn))
 (selected:derives G (ArithmeticFusedPrepaidBudgetInputs.inputs O s v e (W.absolute O (Succ g)) (var a) B arg T I fn X Y u)):
 let nv:=Win.narrow v e I in
 derives G (ArithmeticFusedCapturedSlotOriginReturn.origin O (K s) (interpretation s) (source s) (ArithmeticFusedCapturedPrefix.target s nv)
  (ArithmeticFusedFutureGuardedFrame.worlds s nv) (bound s) (tick nv) (seed s) (W.absolute O (Succ g)) (depth nv) (context nv) fn (pi X Y)).
Proof.
 pose (nv:=Win.narrow v e I). pose (win:=and_left _ _ _ (and_left _ _ _ selected)).
 pose (nr:=ArithmeticFusedPrepaidBudgetWindow.ready G s v w Z e I ready within bi win).
 pose (point:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ selected))).
 eapply (ArithmeticFusedCapturedSlotOriginReturn.fresh G O s nv);[exact (C.facts nr C.Started)| |].
 - eapply ArithmeticFusedPrepaidBudget.promote_to;[|exact root].
   eapply right_equality;[apply ArithmeticEquality.symmetry,W.strict|apply ArithmeticAdditionCancellation.extend_right].
 - eapply imp_elim;[eapply imp_elim;[|apply ArithmeticTypedLiftFresh.variable_not_lambda]|exact head].
   eapply (ArithmeticFusedCapturedSlotOriginCapture.variable G O s nv a B fn (pi X Y));[exact (C.bound_eq nr)|exact (C.facts nr C.OriginModel)|
   exact model|exact (C.facts nr C.Funding)|exact identity|exact (C.facts nr C.Started)|exact (C.facts nr C.Retained)|exact memory|
   exact typed|exact (and_left _ _ _ (and_left _ _ _ point))].
Defined.
End ArithmeticFusedPrepaidBudgetOrigin.
Print Assumptions ArithmeticFusedPrepaidBudgetOrigin.variable.
