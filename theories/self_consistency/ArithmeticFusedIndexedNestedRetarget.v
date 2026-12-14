From PTSrk.SelfConsistency Require Import ArithmeticFusedFramedRetarget ArithmeticFusedFutureWindow ArithmeticOrderDeductions StructuralCodes ArithmeticCheckerProgram ArithmeticFusedIndexedNestedJoin ArithmeticFusedIndexedNestedBody ArithmeticFusedCapturedNumerics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticQuantifierBlocks ArithmeticFormulaActions ArithmeticGroundHornSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypingOffsetOrigin ArithmeticTypingFunctionality
 ArithmeticCheckerFacts ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureTyping
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedTerminalProductGrades ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedSlots
 ArithmeticFusedResidualObservation ArithmeticFusedGradedResult ArithmeticFusedResidualResult ArithmeticFusedGradedLeaves ArithmeticFusedIndexedMemoryResult
 ArithmeticFusedCapturedSlotOriginCall ArithmeticWorkerConstructionSetup ArithmeticFusedCapturedMemory.
Module ArithmeticFusedIndexedNestedRetarget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation joint:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation world:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation dst:=ArithmeticFusedCapturedPrefix.target.
Local Abbreviation orig:=ArithmeticFusedCapturedSlotOriginReturn.origin.
Local Abbreviation valid:=ArithmeticFusedResidualObservation.validity.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
(** Build the slot-aware parent while the original closure and the returned body witnesses are available. *)
Local Abbreviation app:=(ArithmeticCheckerProgram.binary StructuralCodes.TApp).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary StructuralCodes.TLam).
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary StructuralCodes.GExtend).
Local Abbreviation ret:=ArithmeticFusedCapturedSlotOriginReturn.returned.
Local Abbreviation mem:=ArithmeticFusedCapturedMemory.origin_point.
Definition assembled G O s v e I0 seed g high f arg T R B ann t D h U X V q q' k C E Cod b r x Y y Z
 (next:=ArithmeticFusedFutureWindow.narrow v e I0) (started:derives G (start s v)) (at_next:derives G (start s next)) (within:derives G (Le e (remaining v))) (paid:derives G (Le g high))
 (head:derives G (joint (local s v) f R (lam D h) X)) (op:derives G (joint (local s v) arg T U V))
 (orig:derives G (mem O (K s) (source s) (dst s v) (bound s) (tick v) (depth v) (context v) (lam D h) X q k C E (lam ann t) B))
 (return0:derives G (ret O (K s) (interpretation s) (source s) (dst s v) (world s v) (bound s) q' (tick v) seed high (Succ k)
 (ext C ann) (depth v) (context v) (ext E U) t Cod b r x Y))
 (A:term) (parent:derives G (joint (local s next) (app f arg) A y Z))
 (body:derives G (valid (world s next) seed g (ArithmeticFusedGradedResult.root (local s next) x Y))):
 derives G (ArithmeticFusedIndexedMemoryResult.point O (source s) (tick next) (local s next) (world s next) seed g (app f arg) A x Y).
Proof.
 pose proof (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ started) as mk.
 pose proof (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ started) as mj.
 assert (same:derives G (Eq y x)).
 { eapply (ArithmeticFusedIndexedNestedBody.captured G O (K s) (interpretation s) (source s) (dst s v) (world s v)
    (bound s) q q' (tick v) seed high k C E (depth v)(context v)(env v) f arg ann t B D h U X V Cod b r x Y y);
   [exact mk|exact mj|exact orig|exact return0|field (and_left _ _ _ head)|field (and_left _ _ _ op)|
    field (and_left _ _ _ (and_right _ _ _ head))|field (and_left _ _ _ (and_right _ _ _ op))|
    field (and_left _ _ _ (and_right _ _ _ parent))]. }
 eapply (ArithmeticFusedIndexedNestedJoin.matched G O s next seed g g (app f arg) A y Z x Y r);
 [exact at_next|apply ArithmeticOrderDeductions.reflexive|exact parent|exact same| |exact body].
 pose proof (and_left _ _ _ (and_left _ _ _ return0)) as closure.
 apply and_intro;[field (and_left _ _ _ (and_left _ _ _ closure))|apply and_intro;[field (and_right _ _ _ closure)|]].
 apply imp_intro;eapply (ArithmeticFusedFramedRetarget.origin _ O (K s) (interpretation s) (source s) (dst s v)
  (target s) (target_depth v) (remaining v) _ (bound s) (tick v) seed high e g I0).
 - apply under;exact within.
 - apply under;exact within.
 - apply under;exact paid.
 - eapply imp_elim;[apply under;field return0|apply here].
Defined.
End ArithmeticFusedIndexedNestedRetarget.
Print Assumptions ArithmeticFusedIndexedNestedRetarget.assembled.
