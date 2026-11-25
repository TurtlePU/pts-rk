(** Keep the remembered source tables at their original amount while the
    stored arguments carry a separately purchased window and grade. *)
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
 ArithmeticFiniteSetActions ArithmeticFusedMemoryPremise ArithmeticFusedCapturedSlotOriginReturn.
Module ArithmeticFusedPrepaidReturn.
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
Definition fresh G O s v P Q m tick0 seed g fn T h (started:derives G (start s v))
 (span:derives G (Le (Add (passed v) h) (duration s)))
 (state:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (captured:derives G (ArithmeticFusedCapturedSlotOrigin.origin O (K0 s) P Q m tick0 (depth v) (context v) fn T)):
 derives G (F.origin O (K0 s) (interpretation s) P Q (wr s v h) m tick0 seed g (depth v) (context v) fn T).
Proof.
 pose proof (push 1 (cap s) G _ state) as ss;unfold raise in ss;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in ss.
 pose proof (push 1 (cap s) G _ captured) as cc;unfold raise in cc;rewrite ArithmeticFusedCapturedSlotOrigin.origin_ren in cc.
 eapply (eliminate 1 (cap s));[|exact (Win.construct G s v h started span)]. unfold raise;rewrite F.origin_ren,interp_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,Win.narrow_ren.
 pose (s':=move_setup Datatypes.S s). pose (v':=Win.narrow (move_frame Datatypes.S v) (shift_term h) (Var 0)).
 eapply (F.fresh _ (rename_parameters Datatypes.S O) s' v' (pr Datatypes.S P) (pr Datatypes.S Q)
   (shift_term m) (shift_term tick0) (shift_term seed) (shift_term g) (shift_term fn) (shift_term T)).
 - eapply and_right;apply here.
 - apply under;exact ss.
 - apply under;exact cc.
Defined.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Section Body.
Context (G:list formula) (O:parameters) (P:ArithmeticTypingOffsetParameters.parameters) (s:setup)
 (v:ArithmeticFusedFutureFrameEntries.frame) (fn q k C E ann body B r Cod a av b bv X Z u seed g arg T h f D0:term)
 (H:ArithmeticFusedCapturedActivation.requirements G O s v)
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (MEM:derives G (F.point O (K0 s) (interpretation s) P (ArithmeticFusedCapturedPrefix.target s v) (wr s v h)
 (bound s) (tick v) seed g (depth v) (context v) fn (pi X Z) q k C E (lam ann body) B))
 (GR:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv))
 (M:derives G (ArithmeticFusedFutureWorldEnvironment.initial (local s v)))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (bound s)))
 (ARG:derives G (ArithmeticFusedComputedArgument.atom (local s v) u X))
 (BP:derives G (Le (pi X Z) (val (bound s)))).

Context (staged:derives G (ArithmeticFusedMemoryPremise.answer O s v h seed g f D0 arg T))
 (subj:derives G (rr s v arg u)) (class:derives G (rr s v T X)).
Let Q:=ArithmeticFusedCapturedPrefix.target s v.
Let original:=and_left _ _ _ MEM.
Let start0:=ArithmeticFusedCapturedActivation.started H.
Definition appended:derives G (ArithmeticFusedCapturedSlots.slots (K0 s) (interpretation s) (wr s v h)
 seed g (depth v) (context v) (ext E u)).
Proof.
 pose proof (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ start0) as mk.
 eapply (ArithmeticFusedCapturedSlots.append _ (K0 s) (interpretation s) (wr s v h) seed g (depth v) (context v) E u X);
 [exact mk|exact (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ start0)|eapply and_right;exact MEM|
  exact (ArithmeticFusedPrepaidArgument.selected G O s v h seed g f D0 arg T u X mk subj class staged)|
  exact (ArithmeticFusedTerminalReserve.named G O s v h seed g f D0 arg T u X mk subj class staged)].
Defined.
Definition body_return:derives G (F.answer O (K0 s) (interpretation s) P Q (wr s v h) (bound s)
 (Succ q) (tick v) seed g (ArithmeticFusedCapturedNumerics.width O s)
 (Succ k) (ext C ann) (depth v) (context v) (ext E u) body Cod b r).
Proof.
 pose proof (ArithmeticFusedCapturedContractionBody.inputs G O P s v fn q k C E ann body B r Cod a av b bv X Z u
   H size original GR M PA ARG BP) as in0.
 pose proof (ArithmeticFusedCapturedContractionBody.envelope G O P s v fn q k C E ann body B r Cod a av b bv X Z u
   H size original GR M PA ARG BP) as env.
 eapply F.from_capsule.
 - eapply (ArithmeticFusedCapturedCapsule.total G O P s v (Succ q) (Succ k) (ext C ann) (ext E u) body Cod b bv r);
   [exact in0|eapply and_right;exact env|apply ArithmeticFusedClosureIndex.live_append;field original].
 - eapply and_left;eapply and_left;exact in0.
 - exact appended.
Defined.
End Body.
End ArithmeticFusedPrepaidReturn.
Print Assumptions ArithmeticFusedPrepaidReturn.fresh.
Print Assumptions ArithmeticFusedPrepaidReturn.body_return.
