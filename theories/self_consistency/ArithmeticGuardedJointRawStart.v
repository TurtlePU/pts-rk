(** Price the first raw digit of an original source child at the starting
    tower row. This bound retains the time available at a later firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSourceLocations ArithmeticTermTowerBounds ArithmeticParallelPassObservation ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticTypedSourceTransfer
 ArithmeticTypedSourceParallelEntries ArithmeticCapturedSourceScopes ArithmeticNeutralApplicationResiduals.
Module ArithmeticGuardedJointRawStart.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation price:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation seed:=ArithmeticProjectedSweepWindow.source. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row.
Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Local Opaque it.
Definition scoped G mid p n x t r u y H (m:derives G (frame p))(v:derives G (row p n t x r u y H))
 (ns:derives G (Le n (seed mid)))(xs:derives G (Le x (seed mid)))(ts:derives G (Le t (seed mid)))(sa:sc G n x)(sb:sc G (Succ n)t):
 derives G (Le (Add n y)(price mid)).
Proof.
 eapply (ArithmeticProjectedRawInput.observe G (it 21 (seed mid)) n Zero x t);[exact sa|exact sb|apply zero|eapply transitive;[exact ns|apply ArithmeticTermTowerBounds.increasing]|
 eapply transitive;[exact xs|apply ArithmeticTermTowerBounds.increasing]|eapply transitive;[exact ts|apply ArithmeticTermTowerBounds.increasing]|].
 intros J f y0 move val;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in val.
 pose proof (move _ ns) as n0;cbn [rename_formula] in n0;rewrite ArithmeticProjectedNormalSweeps.source_ren in n0.
 destruct (ArithmeticCapturedSourceScopes.at_input J (moved f mid)(ren f p)(rn f n)(rn f x)(rn f t)(rn f y)(rn f r)(rn f u)(rn f H)y0
 ltac:(lift move m frame_rename) ltac:(lift move v ArithmeticNeutralApplicationResiduals.row_ren) n0 val) as [ok bound].
 cbn [rename_formula rename_term];unfold price;rewrite ArithmeticTermTowerBounds.iterate_rename;exact bound.
Qed.
Theorem actual G mid p n x t r u y H (m:derives G (frame p))(v:derives G (row p n t x r u y H))
 (mt:derives G (mods (at_model mid)))(arg:derives G (nf (at_model mid)n x))(body:derives G (nf (at_model mid)(Succ n)t))
 (sm:derives G (Le (normal_bound (at_model mid))(seed mid))):derives G (Le (Add n y)(price mid)).
Proof.
 pose (ns:=transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 0 arg) sm).
 pose (xs:=transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 1 arg) sm).
 pose (ts:=transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 1 body) sm).
 eapply (ArithmeticProjectedNormalInputs.with_inputs G (at_model mid)(at_model mid)n x t _ mt mt body arg);intros J f move sa sb.
 cbn [rename_formula rename_term];unfold price;rewrite ArithmeticTermTowerBounds.iterate_rename.
 eapply (scoped J (moved f mid)(ren f p)(rn f n)(rn f x)(rn f t)(rn f r)(rn f u)(rn f y)(rn f H));
 [lift move m frame_rename|lift move v ArithmeticNeutralApplicationResiduals.row_ren| | | |exact sa|exact sb].
 - pose proof (move _ ns) as z;cbn [rename_formula] in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
 - pose proof (move _ xs) as z;cbn [rename_formula] in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
 - pose proof (move _ ts) as z;cbn [rename_formula] in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
Qed.
End ArithmeticGuardedJointRawStart.
Print Assumptions ArithmeticGuardedJointRawStart.actual.
