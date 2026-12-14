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
 ArithmeticFiniteSetActions ArithmeticAdditionCancellation ArithmeticFusedZeroSelection ArithmeticFusedMemoryActivation ArithmeticFusedPrepaidBudgetInputs ArithmeticFusedPrepaidBudgetWindow ArithmeticFusedPrepaidBudgetNamed ArithmeticFusedGradedFunding
 ArithmeticFusedMemoryHorizon ArithmeticFusedGradedCaptureBody ArithmeticFusedGradedLookup ArithmeticFusedFutureSourceMemory ArithmeticFusedEnvironmentWidth ArithmeticAdditionOrder ArithmeticEquality
 ArithmeticFusedMemoryPremise ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedPrepaidReturn
 ArithmeticFusedPrepaidRows ArithmeticFusedPrepaidBudgetReturn ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudgetArgument
 ArithmeticFusedFutureFamilyContext ArithmeticFusedMemorySource ArithmeticFusedApplicationRange ArithmeticFusedSourceRange ArithmeticTypingRowDescent ArithmeticNormalizedProgram ArithmeticCheckerFacts ArithmeticFusedFutureFamilyBinder.
Module ArithmeticFusedPrepaidBudgetSelected.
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
Context (G:list formula) (O:parameters) (s:setup) (v:frame)
 (fn q k C E ann c B r Cod a av b bv X Y u g arg T e f D0 I0 w Z:term).
Let h:=Add (W.stride O) e.
Let nv:=Win.narrow v h I0.
Let high:=W.absolute O (Succ g).
Let seed:=ArithmeticFusedGradedFunding.seed s.
Let body:=var c.
Let Q:=ArithmeticFusedCapturedPrefix.target s nv.
Let world:=ArithmeticFusedFutureGuardedFrame.worlds s nv.
Let data:=ArithmeticFusedPrepaidRows.Parameters (K0 s) (target s) (target_depth v)
 (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed (W.absolute O g).
Context (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z)
 (model:derives G (conditions O)) (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (within:derives G (Le h (remaining v))) (index:derives G (Le I0 (ArithmeticFusedApplicationRange.capacity s)))
 (bought:derives G (ArithmeticFusedPrepaidBudgetInputs.inputs O s v h high f D0 arg T I0 fn X Y u))
 (subj:derives G (rr s v arg u)) (class:derives G (rr s v T X)).
Context (capsule:derives G (F.point O (K0 s) (interpretation s) (source s) Q world
  (bound s) (tick nv) seed high (depth v) (context v) fn (pi X Y) q k C E (lam ann body) B))
 (grades:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv)).
Definition variable d (depth_ok:derives G (Le d (R.carrier O))):
 derives G (A.answer O (interpretation s) data (source s) Q h (bound s) (Succ q) (tick nv) high
  (Add (W.absolute O g) d) (ArithmeticFusedCapturedNumerics.width O s) (Succ k) (ext C ann) (depth nv) (context nv) (ext E u) body Cod b r).
Proof.
 pose (pair:=and_left _ _ _ bought). pose (win:=and_left _ _ _ pair).
 pose (nr:=ArithmeticFusedPrepaidBudgetWindow.ready G s v w Z h I0 ready within index win).
 pose (st:=ArithmeticFusedFutureFamilyContext.facts nr ArithmeticFusedFutureFamilyContext.Started).
 pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s nv st).
 pose (paid:=ArithmeticAdditionCancellation.extend_right G (ArithmeticFusedMemoryActivation.charge O) e).
 pose (active:=ArithmeticFusedMemoryActivation.funded G O s nv w _ nr model old paid).
 pose (initial:=ArithmeticFusedGradedCaptureBody.initial G s nv w _ nr).
 pose (identity0:=transitive _ _ _ _ identity (ArithmeticFusedCapturedActivation.width_bound active)).
 pose (atom:=and_left _ _ _ (and_right _ _ _ bought)). pose (price:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bought))).
 pose (operand:=ArithmeticFusedPrepaidBudgetNamed.named G O (source s) (tick nv) (local s nv) world
   (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed high arg T u X mk subj class (and_right _ _ _ (and_right _ _ _ pair))).
 pose (argpoint:=and_left _ _ _ operand).
 eapply A.variable;[exact mk|reflexivity|reflexivity| | |].
 - eapply (ArithmeticFusedCapturedSlots.append G (K0 s) (interpretation s) world seed high (depth nv) (context nv) E u X);
   [exact mk|exact (ArithmeticFusedFutureGuardedCompletion.target_model G s nv st)|eapply and_right;exact capsule|
    field (and_left _ _ _ (and_left _ _ _ argpoint))|field (and_right _ _ _ argpoint)].
 - eapply right_equality;[apply ArithmeticEquality.symmetry,W.strict|apply ArithmeticAdditionOrder.right_monotone,successor_right,depth_ok].
 - exact (F.total G O (source s) s nv fn q k C E ann body B r Cod a av b bv X Y u seed high arg T active
   (ArithmeticFusedFutureFamilyContext.bound_eq nr) capsule grades initial identity0 atom price argpoint).
Defined.
End Call.
End ArithmeticFusedPrepaidBudgetSelected.
Print Assumptions ArithmeticFusedPrepaidBudgetSelected.variable.
