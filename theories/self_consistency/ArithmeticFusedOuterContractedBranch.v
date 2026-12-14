(** The contracted branch of the literal fifteen-variable application row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticFusedFutureFrameEntries
 ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationWindow
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedIndexedNestedRequest ArithmeticFusedMemoryCall ArithmeticFusedOuterContractedCompact
 ArithmeticFusedOuterContractedProduct ArithmeticFusedOuterContractedGenerate ArithmeticFusedOuterContractedEndpoint
 ArithmeticFusedOuterApplicationStrict ArithmeticWorkerConstructionSetup ArithmeticFusedZeroFrameWitnesses ArithmeticFusedOuterApplicationChildren.
Module ArithmeticFusedOuterContractedBranch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection
 ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed.
Local Abbreviation rn:=rename_term. Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation one:=(Succ Zero).
Local Abbreviation stride:=ArithmeticFusedPrepaidBudgetScale.stride.
Local Abbreviation pm:=ArithmeticFusedOuterApplicationChildren.map.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition contract G X u V q H B VB ann h (b:named G X u V q H B VB)
 (paid:derives G (Le (Add (stride (observer X)) (remaining (caller X))) (horizon X)))
 (literal:derives G (Eq (u 1) (lam ann h))):derives G (ArithmeticFusedOuterContractedEndpoint.result X).
Proof.
 pose (s:=physical X). pose (v:=current X). pose (p:=assignment X).
 pose (l:=locals (chosen b)). pose (r:=prepared l). pose (fr:=frame0 r). pose (c:=scene r).
 assert (result0:derives G (ArithmeticFusedOuterContractedCompact.result (K s)(depth v)(env v)(p 2)(p 3))).
 { eapply (ArithmeticFusedOuterApplicationStrict.run G X u V q H B VB ann h Zero b paid literal).
   intros call arg fn origin0.
   eapply (ArithmeticFusedOuterContractedGenerate.generate G s v (width0 X)(box X) (p 2)(p 3)(p 6) ann h (u 2));
    [exact fr|exact (ArithmeticFusedOuterApplicationWindow.parent _ _ _ _ _ _ _ _ _ _ _ _ _ c)|
     field (and_left _ _ _ (and_right _ _ _ fn))|
     field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ arg)))|field (ArithmeticFusedMemoryCall.argument call)]. }
 eapply ex_elim;[exact result0|]. unfold shift_formula;rewrite ArithmeticFusedOuterContractedEndpoint.result_ren.
 match goal with |-derives (?entry::?ctx) _=>
 pose (i:=Datatypes.S);
 assert (mv:ArithmeticFusedZeroFrameWitnesses.move G (entry::ctx) i) by (intros t ht;apply under;exact (renaming _ _ i ht));
 pose (b':=ArithmeticFusedOuterContractedProduct.carry G _ i X u V q H B VB mv b);
 pose proof (and_right _ _ _ (here ctx entry)) as sub end.
 pose proof (mv _ literal) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 pose proof (mv _ paid) as charged.
 eapply (ArithmeticFusedOuterApplicationStrict.run _ (move i X)(pm i u)(pm i V)(pm i q)(rn i H)(rn i B)(rn i VB)
 (rn i ann)(rn i h)(Var 0) b' charged lit).
 intros call arg fn origin0. eapply (ArithmeticFusedOuterContractedEndpoint.finish _ (move i X)(pm i u)(pm i V)(pm i q)(rn i H)(rn i B)(rn i VB)
  (rn i ann)(rn i h)(Var 0) b');[exact charged|exact lit|exact sub|exact call|exact arg|exact fn|exact origin0].
Defined.
End ArithmeticFusedOuterContractedBranch.
Print Assumptions ArithmeticFusedOuterContractedBranch.contract.
