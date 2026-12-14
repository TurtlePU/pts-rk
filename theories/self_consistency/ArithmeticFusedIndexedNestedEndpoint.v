(** Identify the completed parent in its advertised table and validate it using the independently typed captured body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticTypingOffsetSetup ArithmeticFusedFramedPaid ArithmeticFusedFutureWindow StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedMemoryCall ArithmeticFusedApplicationRange
 ArithmeticFusedFutureComputedEntry ArithmeticFusedPrepaidRows ArithmeticFusedFramedSetup ArithmeticFusedFramedRowsDispatch ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics
 ArithmeticFusedIndexedNestedTotal ArithmeticFusedIndexedNestedRetarget ArithmeticFusedIndexedNestedRequest ArithmeticFusedIndexedMemoryNamed ArithmeticFusedResidualResult
 ArithmeticWorkerBodyParallelResetGrade ArithmeticWorkerConstructionSetup ArithmeticTypingRowDescent.
Module ArithmeticFusedIndexedNestedEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedIndexedNestedRequest.ArithmeticFusedIndexedNestedRequest.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module I0:=ArithmeticFusedMemoryCall.ArithmeticFusedMemoryCall.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module R:=ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module Scale:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module D:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Local Abbreviation low s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation seed0:=ArithmeticFusedFramedFunding.seed. Local Abbreviation L:=Scale.absolute.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp). Local Abbreviation joint:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation wr:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition body_return O s v p q k CT E ann tm Cod b x Y:=B.returned O (low s) (interpretation s) (source s) (ArithmeticFusedCapturedPrefix.target s v)
 (wr s v) (bound s) (Succ q) (tick v) (seed0 s) (L O (Succ (grade p))) (Succ k) (ext CT ann) (depth v) (context v)
 (ext E (value0 p)) tm Cod b (rank0 p) x Y.
Definition result G O s v p w z q k CT E ann tm A Cod a av b bv x Y
 (r:C.ready G s v w z) (call:I0.inputs G O s v (domtype p) (codtype p) (value0 p))
 (h:derives G (req O s v p))
 (orig:derives G (capsule O s v p q k CT E (lam ann tm) A))
 (formed:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k CT ann tm A (rank0 p) Cod a av b bv))
 (ret:derives G (body_return O s v p q k CT E ann tm Cod b x Y)):derives G (output O s v p).
Proof.
 pose (st:=C.facts r C.Started). pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st).
 pose (PF:=ArithmeticFusedApplicationRange.family s v w z).
 assert (op:derives G (operand O s v p)) by (field h).
 assert (parent:derives G (joint (local s (next v p)) (app (function p) (argument p)) (classifier p) (result0 p) (type0 p))) by (field h).
 pose proof (ArithmeticFusedIndexedNestedTotal.total G O s v w z (source s) (lam (annot p) (body p)) q k CT E ann tm A (rank0 p) Cod a av b bv
   (domtype p) (codtype p) (value0 p) (argument p) (domain0 p) (grade p) PF (horizon p) x Y r (ltac:(field h)) (ltac:(field h)) (ltac:(field h))
   call orig formed op (ltac:(intros H i mv rs ns sel rt nt wt it ss vv ob phase pp setup;
   pose proof (mv _ (ArithmeticFusedFutureWindow.prefix G s v st)) as mt;
   rewrite ArithmeticTypingOffsetSetup.conditions_rename,target_ren in mt;
   exact (ArithmeticFusedFramedPaid.rules H ob ss vv (Succ (rename_term i k))
    (ext (rename_term i CT) (rename_term i ann)) rs ns sel rt nt wt it (rename_term i (grade p))
    (R.remembered ob (R.F.ren i PF)) (rename_term i (horizon p)) setup mt))) ret) as valid.
 unfold output. eapply (ArithmeticFusedIndexedMemoryNamed.point G O (source s) (tick (next v p)) (local s (next v p)) (wr s (next v p))
  (seed0 s) (L O (grade p)) (app (function p) (argument p)) (classifier p) x Y (result0 p)(type0 p));
  [exact mk|field (and_left _ _ _ (and_right _ _ _ parent))|field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parent)))|].
 eapply (ArithmeticFusedIndexedNestedRetarget.assembled G O s v (horizon p) (insertion0 p) (seed0 s) (L O (grade p)) (L O (Succ (grade p)))
 (function p)(argument p)(domain0 p)(pi (domain0 p)(codomain p)) A ann tm (annot p)(body p)(value0 p)(pi (domtype p)(codtype p))(domtype p)
 q (Succ q) k CT E Cod b (rank0 p) x Y (result0 p)(type0 p)).
 - exact st.
 - field h.
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|field h].
 - eapply right_equality;[apply symmetry,Scale.strict|apply ArithmeticAdditionCancellation.extend_right].
 - field h.
 - exact (and_left _ _ _ op).
 - exact (and_left _ _ _ orig).
 - exact ret.
 - exact parent.
 - exact valid.
Defined.
End ArithmeticFusedIndexedNestedEndpoint.
Print Assumptions ArithmeticFusedIndexedNestedEndpoint.result.
