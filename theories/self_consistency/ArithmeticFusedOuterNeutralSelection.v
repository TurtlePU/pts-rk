(** A selected neutral head yields the bounded outer application result.
    The original rule assignment and its five selected children provide
    the numerical grades, computation rows, and the caller's output bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCheckerProgram
 ArithmeticFusedFutureApplicationInputs ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedAssembly ArithmeticFusedFutureObserverChoice
 ArithmeticFusedPrepaidBudgetRule ArithmeticFusedOuterBinderPrices ArithmeticFusedOuterBinderInputs
 ArithmeticFusedIndexedApplicationInputs ArithmeticFusedIndexedNestedNeutralApplication
 ArithmeticFusedOuterApplicationChildren ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationWindow
 ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed ArithmeticFusedOuterApplicationReadback
 ArithmeticFusedIndexedWindow ArithmeticFusedCapturedMemory ArithmeticFusedFutureGuardedFrame ArithmeticFusedGradedLeaves
 ArithmeticFusedEnvironmentWidth ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticFusedOuterApplicationValidity
 ArithmeticFusedOuterNeutralJoint ArithmeticFusedOuterNeutralApplication ArithmeticFusedOuterNeutralResult.
Module ArithmeticFusedOuterNeutralSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (Domain, Classifier).
Import ArithmeticFusedOuterApplicationChildren.ArithmeticFusedOuterApplicationChildren (DomainGrade, CodomainGrade).
Local Abbreviation app:=(binary TApp).
Section Selection.
Context (G:list formula) (X:request) (u V q:nat->term) (H B VB:term) (b:named G X u V q H B VB).
Let s:=physical X. Let v:=current X. Let g:=grade X. Let O:=observer X. Let p:=assignment X.
Let extended:=ArithmeticFusedOuterApplicationReadback.extend p u H B.
Let l:=locals (chosen b). Let r:=prepared l. Let c:=scene r. Let frame:=frame0 r.
Let st:=ArithmeticFusedFutureFamilyContext.facts frame ArithmeticFusedFutureFamilyContext.Started.
Let req:=ArithmeticFusedOuterApplicationReadback.physical_data _ _ _ _ _ _ _ _ b.
Let out i:=ArithmeticFusedOuterApplicationReadback.outputs _ _ _ _ _ _ _ _ b i.
Let grades:=ArithmeticFusedOuterApplicationChildren.outside (ArithmeticFusedOuterApplicationFamily.source c).
Local Abbreviation debt:=(ArithmeticFusedIndexedApplicationInputs.children (ArithmeticFusedOuterBinderPrices.world s v)
 (ArithmeticFusedIndexedNestedNeutralApplication.terms O s v g (u 1) extended)).
Definition computed_point (neutral:derives G (Not (lambda (u 1)))):
 derives G (ArithmeticFusedOuterBinderInputs.point O s v g (app (p 2) (p 3)) (p 6) (app (u 1) (u 2)) (u 3)).
Proof.
 apply (ArithmeticFusedOuterNeutralApplication.point G s v (width0 X) (box X) frame q extended req (u 1)).
   + exact (ArithmeticFusedOuterApplicationReadback.function_call _ _ _ _ _ _ _ _ b).
   + exact neutral.
   + exact (and_left _ _ _ (values l 1 ltac:(lia))).
   + exact (and_left _ _ _ (values l 2 ltac:(lia))).
   + apply ArithmeticFusedFutureObserverChoice.replay_input.
   + exact (ArithmeticFusedOuterApplicationFamily.bound _ _ _ _ _ _ _ _ _ _ _ _ _ c).
   + exact (ArithmeticFusedOuterApplicationFamily.observer _ _ _ _ _ _ _ _ _ _ _ _ _ c).
   + apply (ArithmeticFusedFutureGuardedLeaves.source_numeral G s v _ _ st).
     apply (ArithmeticFusedPrepaidBudgetRule.number G s v (width0 X) (box X) _ _ frame);exact (grades DomainGrade).
   + exact (ArithmeticFusedFutureGuardedAssembly.sort_bound G s v _ _ _ _ st (out Domain)).
   + apply (ArithmeticFusedFutureGuardedLeaves.source_numeral G s v _ _ st).
     apply (ArithmeticFusedPrepaidBudgetRule.number G s v (width0 X) (box X) _ _ frame);exact (grades CodomainGrade).
   + exact (ArithmeticFusedFutureGuardedAssembly.sort_bound G s v _ _ _ _ st (out Classifier)).
   + exact (ArithmeticFusedOuterApplicationValidity.children _ _ _ _ _ _ _ _ b).
Defined.
Definition result (neutral:derives G (Not (lambda (u 1))))
 (within:derives G (Le (ArithmeticFusedFutureFrameEntries.remaining (caller X)) (horizon X))):
 derives G (ArithmeticFusedOuterBinderInputs.result O s (caller X) g (app (p 2) (p 3)) (p 6)).
Proof.
 pose (ca:=ArithmeticFusedOuterApplicationFamily.ready c).
 pose (cs:=ArithmeticFusedFutureFamilyContext.facts ca ArithmeticFusedFutureFamilyContext.Started).
 pose (wide:=computed_point neutral).
 pose (res:=and_left _ _ _ (and_left _ _ _ wide)). pose (joined:=and_left _ _ _ res).
 pose (ru:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ joined))).
 pose (rv:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ joined)))).
 pose (value:=ArithmeticFusedIndexedWindow.shrink G (ArithmeticFusedFutureFrameEntries.target s)
  (ArithmeticFusedFutureFrameEntries.target_depth (caller X)) (bound0 X)
  (ArithmeticFusedFutureFrameEntries.remaining (caller X)) (horizon X)
  (ArithmeticFusedFramedFunding.seed s) (ArithmeticFusedPrepaidBudgetScale.absolute O g)
  (ArithmeticFusedPrepaidBudgetScale.absolute O g) _ _ _ _ within (reflexive G _) (and_right _ _ _ (and_right _ _ _ res))).
 pose (rigid:=ArithmeticFusedIndexedNestedNeutralApplication.rigid G (u 1) (u 2)).
 pose (point:=ArithmeticFusedOuterNeutralJoint.join G s (caller X) (width0 X) (box X) ca _ _ _ _ _ _ ru rv value
    ltac:(apply imp_intro,imp_intro,false_elim;eapply imp_elim;[do 2 apply under;exact rigid|apply here])).
 apply (ArithmeticFusedOuterNeutralResult.pack G O s (caller X) (width0 X) (box X) _ _ _ _ (app (u 1) (u 2)) (u 3) ca).
 - exact (ArithmeticFusedOuterApplicationWindow.parent _ _ _ _ _ _ _ _ _ _ _ _ _ c).
 - apply and_intro;[apply and_intro|].
   + apply and_intro;[exact point|apply and_intro;[exact (ArithmeticFusedGradedLeaves.node_bound _ _ _ _ _ _ _ cs point)|exact value]].
   + apply ArithmeticFusedCapturedMemory.selective_rigid;exact rigid.
   + apply imp_intro,imp_intro,false_elim;eapply imp_elim;[do 2 apply under;exact rigid|apply here].
Defined.
End Selection.
End ArithmeticFusedOuterNeutralSelection.
Print Assumptions ArithmeticFusedOuterNeutralSelection.result.
