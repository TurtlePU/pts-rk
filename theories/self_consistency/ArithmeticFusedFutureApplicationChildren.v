(** Consume the actual application IHs at the current frame and the retained
    codomain frame. Allocation is paid by the original codomain typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureApplicationInputs ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilyChild ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFuturePhysicalBinder ArithmeticFusedFutureBinderExecution ArithmeticFusedEnvironmentWidth
 ArithmeticFusedFuturePhysicalShift ArithmeticSupportedLiftResult ArithmeticSupportedEnvironmentComparison.
Module ArithmeticFusedFutureApplicationChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs.
Local Abbreviation point:=ArithmeticFusedFutureBinderExecution.point.
Local Abbreviation result:=ArithmeticFusedFutureBinderExecution.result.
Local Abbreviation child_setup:=ArithmeticFusedFutureBinderExecution.child.
Local Abbreviation after:=ArithmeticFusedFutureBinderExecution.after.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Section Children.
Variables (G:list formula) (s:setup) (v:ArithmeticFusedFutureFrameEntries.frame) (w Z:term) (p:nat->term)
 (M:context G s v w Z p).
Let F:=frame M.
Definition local_result i (local:i<>Range):derives G (result s v (subject p i) (annotation p i)).
Proof.
 assert (hn:depth v i=arity v) by (destruct i;first [reflexivity|contradiction]).
 assert (hc:ctx v p i=domain v) by (destruct i;first [reflexivity|contradiction]).
 pose proof (source M (IH i)) as ih;cbn [input] in ih;rewrite hn,hc in ih.
 pose proof (child_normal _ _ _ _ _ _ i M) as nf;rewrite hn in nf.
 exact (ArithmeticFusedFutureFamilyInstance.use_concrete G s v w Z _ _ (clock_eq F) (fields F)
  ih (facts F Started) (facts F Retained) (facts F Profile) (facts F Window) nf).
Defined.
Definition allocate Y V (dom:derives G (point s v (p 0) (unary TSort (p 5)) Y V)):
 derives G (ArithmeticFusedFuturePhysicalBinder.step_for true s v (p 0) Y).
Proof.
 exact (ArithmeticFusedFutureFamilyBinder.allocate G s v (p 0) (p 5) (p 6) Y V (p 1) (unary TSort (p 7))
  (clock_eq F) (facts F OriginModel) (facts F Started) (facts F Retained) (facts F TimeRoom) (facts F RootWf)
  (source M (Typed Domain)) (child_normal _ _ _ _ _ _ Domain M) (source M DomainGrade) dom (source M (Typed Range))).
Defined.
Variables (Y H0:term) (q:nat->term)
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q)))
 (joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v (p 0) Y q))
 (shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 0) Y q H0)).
Definition resumed:derives G (ArithmeticFusedFutureTypedBinder.resumed_for true s v w (p 0) Y q H0 (remaining v) (insertion v)).
Proof.
 exact (ArithmeticFusedFutureFamilyChild.resumed G s v w (p 0) Y H0 (p 1) (unary TSort (p 7)) q
  (width_eq F) (bound_eq F) (clock_eq F) (facts F OriginModel) (facts F Funding) (facts F Started)
  (facts F Profile) (facts F SourceFloor) fresh joint shift (facts F TimeRoom) (source M (Typed Range))).
Defined.
Definition high_shift:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H0).
Proof.
 assert (ordinary:derives G (ArithmeticFusedFutureTypedBinder.shifted s v (p 0) Y q H0)).
 { apply and_intro;[exact (and_left _ _ _ shift)|].
   eapply (ArithmeticSupportedEnvironmentComparison.environment true);exact (and_right _ _ _ shift). }
 eapply (ArithmeticFusedFuturePhysicalShift.target G s v w (p 0) Y H0 (remaining v) (insertion v) q
  (facts F Started));[rewrite <-(width_eq F);exact (facts F Funding)|
  exact (facts F Profile)|exact (facts F SourceFloor)|exact fresh|exact ordinary].
Defined.
Definition range_result (tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s))):
 derives G (result (child_setup s v q) (after s v (p 0) Y H0) (p 1) (unary TSort (p 7))).
Proof.
 eapply (ArithmeticFusedFutureFamilyChild.run G s v w Z (p 0) Y H0 (p 1) (unary TSort (p 7)) q
  (width_eq F) (bound_eq F) (clock_eq F) (facts F OriginModel) (facts F Funding) (facts F Started)
  (facts F Profile) (facts F SourceFloor) fresh joint shift (facts F TimeRoom) (source M (Typed Range)) (facts F Window));
 [field (facts F Capacities)|field (facts F Capacities)|field (facts F Capacities)|field (facts F Capacities)|
 field (facts F Capacities)|exact tables|exact (fields F 15 ltac:(lia))|exact (source M (IH Range))|exact (child_normal _ _ _ _ _ _ Range M)].
Defined.
End Children.
End ArithmeticFusedFutureApplicationChildren.
Print Assumptions ArithmeticFusedFutureApplicationChildren.local_result.
Print Assumptions ArithmeticFusedFutureApplicationChildren.allocate.
Print Assumptions ArithmeticFusedFutureApplicationChildren.range_result.
Print Assumptions ArithmeticFusedFutureApplicationChildren.high_shift.
