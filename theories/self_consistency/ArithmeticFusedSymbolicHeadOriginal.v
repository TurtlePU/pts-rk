(** Recover the actual supplied WeakTarget row, its shape witnesses and
    its beta substitution in the original path's fixed observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticWeakTargetModelRecovery ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadRootBeta ArithmeticGuardedWeakStripClock ArithmeticFusedSymbolicHeadData ArithmeticGuardedSubstitutionSweep
 ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery ArithmeticReadbackShapeSyntax ArithmeticCallBounds.
Module ArithmeticFusedSymbolicHeadOriginal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGuardedWeakStripClock.ArithmeticGuardedWeakStripClock.
Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation action:=ArithmeticFusedSymbolicHeadStore.action. Local Abbreviation shape:=ArithmeticFusedSymbolicHeadRootBeta.shape.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition observer G p (m:derives G (tables p)):derives G (ready (p 6)p):=and_right _ _ _ (and_right _ _ _ m).
Definition weak G p n t c u x (m:derives G (tables p))(i:derives G (inputs p n t c u x)):derives G (action p n t c u).
Proof.
 pose (M:=observer _ _ m);pose (U:=and_left _ _ _ (and_right _ _ _ i)).
 eapply (ArithmeticFusedSymbolicHeadStore.recover _ _ _ (p 9)(p 10)(p 7)(p 8) _ _ _ _ M);[field m|field m|exact (ArithmeticFusedSymbolicHeadRootBeta.depth _ _ _ _ U)|exact (ArithmeticFusedSymbolicHeadRootBeta.destination _ _ _ _ _ M (and_left _ _ _ i))|field i|exact (ArithmeticFusedSymbolicHeadRootBeta.destination _ _ _ _ _ M U)|field i].
Qed.
Definition normal_shape G p d (m:derives G (tables p))(h:derives G (ArithmeticNormalizedFacts.fact(p 8)(Succ(p 7)) ArithmeticNormalizedProgram.NShape [d]))(bound:derives G (Le d (p 6))):derives G (shape p d).
Proof.
 pose (M:=observer _ _ m);pose (v:=ArithmeticFusedSymbolicHeadData.models _ _ _ M).
 eapply (ArithmeticShapeModelRecovery.recover _ (p 7)(p 10)(Succ(p 9))(p 8)(p 2)(p 3)(Succ(p 1))(p 5)(p 6) ArithmeticReadbackShapeSyntax.Normal d);[field m|field M|exact (ArithmeticWeakTargetModelRecovery.shape_capacity _ _ _ _ _ _ _ _ _ _ _ v)|exact h|exact bound].
Qed.
Definition beta_raw G p n A B a c u x (m:derives G (tables p))(i:derives G (inputs p n (app(lam A B)a)c u x))
 (src:derives G (fact(p 10)(Succ(p 9))Scope [Succ n;B]))(arg:derives G (fact(p 10)(Succ(p 9))Scope [n;a]))
 (sub:derives G (raw (p 9)(p 10)B a u)):derives G (raw (p 1)(p 3)B a u).
Proof.
 pose (M:=observer _ _ m);pose (v:=ArithmeticFusedSymbolicHeadData.models _ _ _ M).
 pose (w:=and_left _ _ _ i);pose (dn:=ArithmeticFusedSymbolicHeadRootBeta.depth _ _ _ _ w).
 pose (s:=ArithmeticFusedSymbolicHeadRootBeta.destination _ _ _ _ _ M w).
 pose (fn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (first_bound G TApp (lam A B)a)) s).
 pose (sb:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (second_bound G TLam A B)) fn).
 pose (sa:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (second_bound G TApp (lam A B)a)) s).
 eapply (ArithmeticSubstitutionModelRecovery.recover _ (p 9)(p 10)(p 1)(p 3)(Add(p 6)(p 0))n Zero a B u);[field m|field M|exact (ArithmeticWeakTargetModelRecovery.substitution_capacity _ _ _ _ _ _ _ _ _ _ _ v)|apply zero|exact src|exact arg|exact sub|apply ArithmeticFusedSymbolicHeadData.depth,dn|apply ArithmeticFusedSymbolicHeadData.code,sb|apply ArithmeticFusedSymbolicHeadData.code,sa].
Qed.
End ArithmeticFusedSymbolicHeadOriginal.
Print Assumptions ArithmeticFusedSymbolicHeadOriginal.weak.
Print Assumptions ArithmeticFusedSymbolicHeadOriginal.normal_shape.
Print Assumptions ArithmeticFusedSymbolicHeadOriginal.beta_raw.
