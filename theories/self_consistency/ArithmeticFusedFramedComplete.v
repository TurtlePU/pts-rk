(** All three structural clauses of the captured rank-zero source induction,
    with the entire dependent readback path paid by the selected prefix. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticFusedFramedRows
 ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup ArithmeticFusedFramedObligations
 ArithmeticFusedFramedApplicationScene ArithmeticFusedFramedApplicationBranch ArithmeticFusedFramedApplicationSource.
Module ArithmeticFusedFramedComplete.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition rules G PF F0 p e (setup:ArithmeticFusedFramedSetup.ready G F0 p)
 (fund:derives G (ArithmeticFusedFramedApplicationScene.allowance F0 p)):
 ArithmeticFusedFramedRowsDispatch.critical G PF (F0,p) e.
Proof.
 apply (ArithmeticFusedFramedObligations.assemble _ _ _ _ _ setup).
 intros J f mv j T L x e0 d O ready setup0 ih st bt bl span depth actual.
 pose (PF1:=ArithmeticFusedFramedRows.R.F.ren f PF). pose (F1:=ArithmeticFusedFramedRows.F.rename_family f F0).
 pose (p1:=ArithmeticFusedFramedRows.R.map (rename_term f) p).
 pose proof (mv _ fund) as paid;rewrite ArithmeticFusedFramedApplicationScene.allowance_ren in paid.
 eapply (ArithmeticFusedFramedApplicationBranch.branch J PF1 F1 p1 Zero _ j T L x e0 d);
 [|exact ready|exact setup0|exact ih|exact st|exact bt|exact bl|exact span|exact depth|exact actual].
 intros K z move a inputs. eapply ArithmeticFusedFramedApplicationSource.spec;[exact inputs|].
 rewrite <-ArithmeticFusedFramedApplicationScene.allowance_ren;exact (move _ paid).
Defined.
End ArithmeticFusedFramedComplete.
Print Assumptions ArithmeticFusedFramedComplete.rules.
