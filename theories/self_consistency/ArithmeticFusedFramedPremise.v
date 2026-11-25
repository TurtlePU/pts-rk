(** Read a strict original premise in the exact shorter least table,
    with the same window and one additional grade only under a binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticMultiplicationOrder
 ArithmeticAdditionCancellation ArithmeticPositiveMonotonicity ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedSourceRange ArithmeticFusedStagedSource ArithmeticFusedStagedDispatch
 ArithmeticFusedFramedRows ArithmeticFusedFramedRowsFamily ArithmeticFusedFramedRowsDispatch.
Module ArithmeticFusedFramedPremise.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module P:=ArithmeticFusedFramedRowsFamily.ArithmeticFusedFramedRowsFamily.
Module D:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module T:=B.T. Module S:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Local Abbreviation row O L k C t A:=(ArithmeticCheckerFacts.fact L (T.carrier O)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A]).
Definition level (binder:bool) d:=if binder then Succ d else d.
Section Original.
Context (G:list formula) (PF:R.F.family) (data:P.payload) (M b j T0 L e d:term).
Let O:=R.F.origin PF.
Context (r:D.ready G PF data) (ih:derives G (R.S.rows P.observation false PF data M b j))
 (state:derives G (T.state O j T0 L)) (bt:derives G (Le T0 (T.pool_limit O))) (bl:derives G (Le L (T.pool_limit O)))
 (space:derives G (Le (S.reserve e M (Succ j)) b)) (depth:derives G (Le (Add d (Succ j)) (T.carrier O))).
Definition original k C t A (line:derives G (row O L k C t A)):
 derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A).
Proof. apply and_intro;[exact (and_left _ _ _ line)|]. eapply ArithmeticPositiveMonotonicity.use_included;
 [exact (T.original_rows G O j T0 L (D.orig _ _ _ r) state)|exact (and_left _ _ _ line)|exact (and_right _ _ _ line)]. Defined.
Definition child (binder:bool) k C t A (line:derives G (row O L k C t A)):
 derives G (spec (fst data) (snd data) k C e (level binder d) t A).
Proof.
 eapply (R.S.child_within P.observation G PF data M b j T0 L e (level binder d));
 [exact ih|exact state|exact bt|exact bl|exact line| |].
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone,successor_right,reflexive|exact space].
 - pose proof (R.S.child_grades G PF d j depth) as grades;destruct binder;[exact (and_right _ _ _ grades)|exact (and_left _ _ _ grades)].
Defined.
Definition paid_binder:derives G (Le (Succ d) (T.carrier O)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (and_right _ _ _ (R.S.child_grades G PF d j depth))]. Defined.
End Original.
End ArithmeticFusedFramedPremise.
Print Assumptions ArithmeticFusedFramedPremise.child.
