(** A paid strict outer application whose captured lambda returns an environment variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
 StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedGradedLookup ArithmeticFusedCapturedMemory
 ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSlotOrigin ArithmeticFusedCapturedCapsule ArithmeticFusedCapturedOrigin
 ArithmeticFusedClosureIndex ArithmeticFusedClosureEnvironment ArithmeticFusedClosureClassifiers ArithmeticFusedResidualResult
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedCapturedActivation ArithmeticFusedCapturedContractionBody
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticWorkerBodyParallelResetGrade ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureMapChoice ArithmeticFusedComputedArgument ArithmeticFusedRankOneReplaySyntax ArithmeticFusedPrepaidArgument ArithmeticFusedTerminalReserve ArithmeticFusedFutureWindow
 ArithmeticFiniteSetActions ArithmeticAdditionCancellation ArithmeticFusedZeroSelection ArithmeticFusedMemoryActivation ArithmeticFusedMemoryHorizon ArithmeticFusedGradedCaptureBody ArithmeticFusedGradedLookup ArithmeticFusedFutureSourceMemory ArithmeticFusedEnvironmentWidth ArithmeticAdditionOrder ArithmeticEquality
 ArithmeticFusedMemoryPremise ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedPrepaidReturn
 ArithmeticFusedPrepaidRows ArithmeticFusedPrepaidBudgetReturn ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudgetArgument
 ArithmeticFusedFutureFamilyContext ArithmeticFusedMemorySource ArithmeticFusedApplicationRange ArithmeticFusedSourceRange ArithmeticTypingRowDescent ArithmeticNormalizedProgram ArithmeticCheckerFacts ArithmeticFusedFutureFamilyBinder.
Module ArithmeticFusedPrepaidBudgetContracted.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Module F:=ArithmeticFusedCapturedSlotOriginReturn.ArithmeticFusedCapturedSlotOriginReturn.
Module Win:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Local Abbreviation wr s v h:=(ArithmeticFusedFutureGuardedFrame.worlds s (Win.narrow v h Zero)).
Local Abbreviation rr s v x y:=(replaced (K0 s) (Succ Zero) (depth v) (env v) x y).
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap s:=(ArithmeticFiniteSetActions.capacity (Succ (ArithmeticTypingOffsetParameters.context_bound (target s)))).
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation app:=(ArithmeticCheckerProgram.binary TApp).
Local Abbreviation var:=(ArithmeticCheckerProgram.unary TVar).
Module W:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module A:=ArithmeticFusedPrepaidBudgetReturn.ArithmeticFusedPrepaidBudgetReturn.
Local Abbreviation row O Lt k D t T:=(ArithmeticCheckerFacts.fact Lt (R.carrier O)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;T]).
Section Call.
Context (G:list formula) (O:parameters) (P:ArithmeticTypingOffsetParameters.parameters) (s:setup)
 (v:ArithmeticFusedFutureFrameEntries.frame) (fn q k C E ann c B r Cod a av b bv X Z u seed g arg T e f D0:term)
 (w box j tab Lt:term).
Let high:=W.absolute O (Succ g).
Let h:=Add (W.stride O) e.
Let body:=var c.
Let data:=ArithmeticFusedPrepaidRows.Parameters (K0 s) (target s) (target_depth v)
 (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed (W.absolute O g).
Context (ready:ArithmeticFusedFutureFamilyContext.ready G s v w box)
 (previous:derives G (W.rows false (ArithmeticFusedApplicationRange.family s v w box) (ArithmeticFusedMemorySource.Retained seed O)
  (ArithmeticFusedMemoryHorizon.step O) (remaining v) j))
 (rows:derives G (R.state (origin s) j tab Lt))
 (bt:derives G (Le tab (R.pool_limit (origin s)))) (bl:derives G (Le Lt (R.pool_limit (origin s))))
 (function:derives G (row (origin s) Lt (arity v) (domain v) f D0))
 (operand:derives G (row (origin s) Lt (arity v) (domain v) arg T))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e (ArithmeticFusedMemoryHorizon.step O) (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed (W.absolute O g) (depth v) (context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f arg))).
Context (model:derives G (conditions O)) (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (MEM:derives G (F.point O (K0 s) (interpretation s) P (ArithmeticFusedCapturedPrefix.target s v) (wr s v h)
 (bound s) (tick v) seed high (depth v) (context v) fn (pi X Z) q k C E (lam ann body) B))
 (GR:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (ARG:derives G (ArithmeticFusedComputedArgument.atom (local s v) u X))
 (BP:derives G (Le (pi X Z) (ArithmeticFusedRankOneReplaySyntax.sibling (bound s))))
 (subj:derives G (rr s v arg u)) (class:derives G (rr s v T X)).
Definition variable d (within:derives G (Le d (R.carrier O))):
 derives G (A.answer O (interpretation s) data P (ArithmeticFusedCapturedPrefix.target s v) h (bound s)
  (Succ q) (tick v) high (Add (W.absolute O g) d) (ArithmeticFusedCapturedNumerics.width O s)
  (Succ k) (ext C ann) (depth v) (context v) (ext E u) body Cod b r).
Proof.
 pose proof (ArithmeticFusedPrepaidBudgetArgument.operands G O s v w box seed g j tab Lt e f D0 arg T
  ready previous rows bt bl function operand reach root memory nf grade) as staged.
 assert (cost:derives G (Le (ArithmeticFusedMemoryActivation.charge O) (remaining v))).
 { eapply transitive with (t:=h);[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[apply (ArithmeticFusedSourceRange.debit G e (ArithmeticFusedMemoryHorizon.step O) j (W.stride O)),reflexive|exact reach]. }
 pose (H:=ArithmeticFusedMemoryActivation.funded G O s v w box ready model old cost).
 pose proof (transitive _ _ _ _ PA (ArithmeticFusedCapturedActivation.width_bound H)) as identity_paid.
 pose proof (ArithmeticFusedGradedCaptureBody.initial G s v w box ready) as initial.
 eapply A.variable;[|reflexivity|reflexivity| | |].
 - apply (ArithmeticFusedCapturedNumerics.worker_conditions G s v (ArithmeticFusedCapturedActivation.started H)).
 - eapply ArithmeticFusedPrepaidReturn.appended;eassumption.
 - eapply right_equality;[apply ArithmeticEquality.symmetry,W.strict|].
   apply ArithmeticAdditionOrder.right_monotone,successor_right,within.
 - exact (ArithmeticFusedPrepaidReturn.body_return G O P s v fn q k C E ann body B r Cod a av b bv X Z u seed high arg T h f D0
   H (ArithmeticFusedFutureFamilyContext.bound_eq ready) MEM GR initial identity_paid ARG BP staged subj class).
Defined.
End Call.
End ArithmeticFusedPrepaidBudgetContracted.
Print Assumptions ArithmeticFusedPrepaidBudgetContracted.variable.
