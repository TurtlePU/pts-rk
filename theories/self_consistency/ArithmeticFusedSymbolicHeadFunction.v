(** Reassembly through the function of an application. If it develops to
    a lambda, the surviving weak-step alternative of its residual is impossible. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticWeakTargetModelRecovery ArithmeticWeakReadbackConstructors ArithmeticNormalizedInversion
 ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations ArithmeticFusedSymbolicHeadData ArithmeticFusedSymbolicHeadResidual ArithmeticFusedSymbolicHeadRootBeta
 ArithmeticGuardedSubstitutionSweep ArithmeticScopeViews ArithmeticArgumentPruning ArithmeticProjectedRawInput.
Module ArithmeticFusedSymbolicHeadFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation action:=ArithmeticFusedSymbolicHeadStore.action. Local Abbreviation result:=ArithmeticFusedSymbolicHeadResidual.result.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation up:=(unary SAppLeft).
Local Abbreviation pRen:=ArithmeticFusedSymbolicHeadStore.ren. Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped. Local Abbreviation st:=ArithmeticFusedSymbolicHeadData.stored.
Definition scope_target G b p n t c u (M:derives G (ready b p))(width:derives G (Le(Add n u)b))(old:derives G (action p n t c u)):scoped G n u.
Proof. eapply ArithmeticFusedSymbolicHeadData.expose;[exact M|exact (ArithmeticFusedSymbolicHeadData.endpoint_scope G true _ _ _ _ _ _ M old
 (ArithmeticFusedSymbolicHeadRootBeta.depth _ _ _ _ width)(ArithmeticFusedSymbolicHeadRootBeta.destination _ _ _ _ _ M width))]. Defined.
Theorem identity G b p n t c u (M:derives G (ready b p))(width:derives G (Le(Add n u)b))(old:derives G (action p n t c u)):derives G (result p n c u t).
Proof. eapply ArithmeticFusedSymbolicHeadResidual.take;[exact old|apply (ArithmeticFusedSymbolicHeadOperations.reflexive _ _ _ _ _ M width (scope_target _ _ _ _ _ _ _ M width old))]. Qed.
Theorem keep G b p n f a g j F A (M:derives G (ready b p))(width:derives G (Le(Add n (app g a))b))(dc:derives G (Le(up j)b))
 (old:derives G (action p n (app f a)(up j)(app g a)))(whole:derives G (step p n (app f a)(app F A)))(arg:derives G (step p n a A))
 (ih:derives G (result p n j g F)):derives G (result p n (up j)(app g a)(app F A)).
Proof.
 pose (dn:=ArithmeticFusedSymbolicHeadRootBeta.depth _ _ _ _ width);pose (dst:=scope_target _ _ _ _ _ _ _ M width old).
 pose (src:=ArithmeticFusedSymbolicHeadData.endpoint_scope G false _ _ _ _ _ _ M old dn (ArithmeticFusedSymbolicHeadRootBeta.source _ _ _ _ _ whole)).
 pose (image:=ArithmeticFusedSymbolicHeadData.image _ _ _ _ _ _ M src dn whole).
 pose (sA:=and_right _ _ _ (ArithmeticScopeViews.node_children G AppNode _ _ _ _ _ (and_left _ _ _ M) image)).
 eapply (ArithmeticFusedSymbolicHeadResidual.cases G p n j g F _ ih);[intros J h m edge|intros J h y m weak edge].
 all:rewrite ArithmeticFusedSymbolicHeadResidual.result_ren,ArithmeticArgumentPruning.unary_rename,!binary_rename;
 pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in mm;
 pose proof (m _ arg) as bA;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in bA;
 pose proof (m _ width) as wide;cbn [rename_formula rename_term] in wide;rewrite binary_rename in wide;
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m dst) as dest;rewrite binary_rename in dest.
 - apply ArithmeticFusedSymbolicHeadResidual.skip;exact (ArithmeticFusedSymbolicHeadOperations.application _ _ _ _ _ _ _ _ mm wide dest edge bA).
 - pose (join:=ArithmeticFusedSymbolicHeadOperations.application _ _ _ _ _ _ _ _ mm wide dest edge bA).
   unshelve eapply (ArithmeticFusedSymbolicHeadResidual.take _ _ _ _ _ _ _ _ join).
   eapply ArithmeticWeakReadbackConstructors.function;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mm)))|exact weak| |].
   + pose proof (m _ sA) as k;rewrite fact_rename in k;exact k.
   + pose proof (m _ (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ whole)) as bound;cbn [rename_formula] in bound;rewrite binary_rename in bound.
     pose proof (m _ dc) as script;cbn [rename_formula] in script;rewrite ArithmeticArgumentPruning.unary_rename in script.
     exact (ArithmeticFusedSymbolicHeadData.weak_price _ _ _ _ _ _ _ mm (m _ dn) bound script (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ join)).
Qed.
Theorem fire G b p n f a g j C D A x (M:derives G (ready b p))(width:derives G (Le(Add n (app g a))b))
 (old:derives G (action p n (app f a)(up j)(app g a)))(arg:derives G (step p n a A))(sub:derives G (raw(p 1)(p 3)D A x))
 (ih:derives G (result p n j g (lam C D))):derives G (result p n (up j)(app g a)x).
Proof.
 pose (dst:=scope_target _ _ _ _ _ _ _ M width old).
 eapply (ArithmeticFusedSymbolicHeadResidual.cases G p n j g (lam C D) _ ih);[intros J h m op|intros J h y m weak edge].
 all:rewrite ArithmeticFusedSymbolicHeadResidual.result_ren,ArithmeticArgumentPruning.unary_rename,binary_rename;
 pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in mm.
 - rewrite binary_rename in op;pose proof (m _ arg) as a0;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in a0.
   pose proof (m _ sub) as s0;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in s0.
   pose proof (m _ width) as w;cbn [rename_formula rename_term] in w;rewrite binary_rename in w.
   pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m dst) as dest;rewrite binary_rename in dest.
   apply ArithmeticFusedSymbolicHeadResidual.skip;exact (ArithmeticFusedSymbolicHeadOperations.contract _ _ _ _ _ _ _ _ _ _ mm w dest op a0 s0).
 - rewrite binary_rename in weak;apply false_elim;eapply ArithmeticNormalizedInversion.weak_no_lambda;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mm)))|exact weak].
Qed.
End ArithmeticFusedSymbolicHeadFunction.
Print Assumptions ArithmeticFusedSymbolicHeadFunction.identity.
Print Assumptions ArithmeticFusedSymbolicHeadFunction.keep.
Print Assumptions ArithmeticFusedSymbolicHeadFunction.fire.
