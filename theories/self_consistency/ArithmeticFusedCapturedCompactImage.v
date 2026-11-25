(** A paid unit insertion selects one actual list in both workers. Its
    compact scope and increased storage index are established on the very
    witness used by the arbitrary-cutoff map. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentMapSetup ArithmeticFusedCapturedCompactScope
 ArithmeticFusedCapturedReturnBudget ArithmeticFusedCapturedReindexPhysical ArithmeticFusedClosureBudget
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedClosureEnvironment ArithmeticFusedFutureLiftedReplay
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedCapturedMemory ArithmeticFusedCapturedNumerics
 ArithmeticFusedZeroSelection ArithmeticFusedPhysicalPrices ArithmeticFusedAtomicAppendBudget
 ArithmeticTypingOffsetReamount ArithmeticTypingOffsetTransport ArithmeticFusedFutureInsertionBinder
 ArithmeticFusedFutureWindow.
Module ArithmeticFusedCapturedCompactImage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module M:=ArithmeticFusedCapturedReindexPhysical.ArithmeticFusedCapturedReindexPhysical.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation norm:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation scope:=ArithmeticTypedEnvironmentSyntax.scoped.
Local Abbreviation one:=(Succ Zero).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition point K m q c n k E F:=And (M.image K c n k E F)
 (And (stored (norm m) (Succ q) F) (scope (C.source K) (Succ n) k F)).
Definition result K m q c n k E:=exists_block 1 (M.limit K E) (point (C.up_parameters 1 K)
 (up 1 m) (up 1 q) (up 1 c) (up 1 n) (up 1 k) (up 1 E) (Var 0)).
Definition restore G K J m q c n k E F (work:derives G (C.conditions K))
 (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (C.source K) m))
 (depth0:derives G (Le (Succ n) (budget m))) (arity0:derives G (Le k (budget m)))
 (index:derives G (Le (Succ q) m)) (old:derives G (stored (norm m) q E))
 (image:derives G (M.image K c n k E F)):derives G (point K m q c n k E F).
Proof.
 pose proof (C.transport_conditions _ _ work) as tr.
 pose proof (T.map_conditions _ _ tr) as maps0.
 apply and_intro;[exact image|].
 eapply ArithmeticFusedCapturedCompactScope.unit;
   [exact room|exact (T.original_model _ _ tr)|exact (T.worker_model _ _ tr)|exact (T.completion_model _ _ tr)|
    exact (ArithmeticEnvironmentMapSetup.map_model _ _ maps0)|field image|field image|exact depth0|exact arity0|exact index|exact old].
Defined.
Definition choose G K J m q c n k E (work:derives G (C.conditions K))
 (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (C.source K) m))
 (depth0:derives G (Le (Succ n) (budget m))) (arity0:derives G (Le k (budget m))) (index:derives G (Le (Succ q) m))
 (old:derives G (stored (norm m) q E)) (cut:derives G (Le c n)) (sc:derives G (scope (C.source K) n k E)):
 derives G (result K m q c n k E).
Proof.
 pose (b:=M.limit K E).
 pose proof (push 1 b G _ work) as wk;unfold raise in wk;rewrite C.conditions_rename in wk.
 pose proof (push 1 b G _ room) as rr;unfold raise in rr;rewrite ArithmeticFusedRankOneReplaySyntax.room_ren in rr.
 pose proof (push 1 b G _ old) as ss;unfold raise in ss;rewrite ArithmeticFusedClosureBudget.stored_ren,
 ArithmeticFusedRankOneReplaySyntax.sibling_ren in ss.
 pose proof (push 1 b G _ depth0) as dd;pose proof (push 1 b G _ arity0) as aa.
 unfold raise in dd,aa;cbn [rename_formula rename_term] in dd,aa;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in dd,aa.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 1 b);[|exact (M.unit_image G K n k E c work cut sc)].
 eapply (restore _ (C.up_parameters 1 K) (up_parameters 1 J));[apply under;exact wk|apply under;exact rr|
  apply under;exact dd|apply under;exact aa|apply under;exact (push 1 b G _ index)|apply under;exact ss|apply here].
Defined.
Definition plus_one G n:derives G (Eq (Add n one) (Succ n)).
Proof. eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply ArithmeticEquality.successor,arithmetic,addition_zero]. Defined.

Definition captured G s v w z (ready:R.ready G s v w z) O P Q m0 k C0 E t A u B c I X
 (small:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (origin0:derives G (ArithmeticFusedCapturedMemory.origin_point O (C.source (worker s)) P Q (bound s) (tick v)
   (depth v) (context v) u B m0 k C0 E t A))
 (world:derives G (W.world (ArithmeticFusedFutureGuardedFrame.worlds s v) one I (depth v) (context v) c X)):
 derives G (result (worker s) (bound s) m0 c (depth v) k E).
Proof.
 pose proof (R.facts ready R.Started) as st.
 pose proof (R.facts ready R.Funding) as fund.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ origin0))) as en.
 pose proof (and_left _ _ _ en) as state.
 pose proof (and_left _ _ _ (and_right _ _ _ state)) as fields.
 assert (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C0 t A)) by (field origin0).
 pose proof (ArithmeticFusedCapturedReturnBudget.paid G s v O m0 k C0 t A (depth v) (context v) one I c X
   (R.clock_eq ready) (R.bound_eq ready) st small ltac:(field origin0) typed world) as index.
 pose proof (and_right _ _ _ world) as ask.
 pose proof (ArithmeticFusedFutureWindow.prefix _ _ _ st) as mp.
 pose (Q1:=ArithmeticTypingOffsetReamount.at_amount (target s) one I).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G _ _ _ _ _ _ _ mp ask) as mq.
 assert (replay:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (C.source (worker s))
   (bound s) (arity v) (domain v) (depth v) (env v))) by (field st).
 assert (wide:derives G (Le (bound s) (budget (bound s)))).
 { eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.sibling|apply ArithmeticFusedClosureEnvironment.value_bound]. }
 eapply choose.
 - exact (and_left _ _ _ (and_right _ _ _ fund)).
 - exact (and_left _ _ _ replay).
 - eapply transitive;[|exact wide]. eapply left_equality;[apply plus_one|].
   exact (ArithmeticFusedPhysicalPrices.physical_depth G s v w z ready one ltac:(field (and_left _ _ _ world))).
 - eapply transitive;[|exact wide]. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
   exact (ArithmeticCheckerFacts.field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
    [k;C0;t;A] 0 typed)|exact (ArithmeticFusedCapturedNumerics.normal_visible G O s (ArithmeticFusedPhysicalPrices.bound_cover G s v w z ready) small)].
 - eapply left_equality;[apply plus_one|field index].
 - field state.
 - exact (ArithmeticTypingOffsetTransport.cutoff G Q1 (depth v) (context v) c X mq ltac:(field ask)).
 - field fields.
Defined.
End ArithmeticFusedCapturedCompactImage.
Print Assumptions ArithmeticFusedCapturedCompactImage.captured.
