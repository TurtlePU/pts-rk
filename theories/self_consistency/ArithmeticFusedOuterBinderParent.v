(** Reassemble the actual physical return and its residual typing from
    the same domain, codomain and body computations at the allocation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureBinderExecution
 ArithmeticFusedFutureGuardedParent ArithmeticFusedFutureSourceMemory ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureTypedBinder
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedEnvironmentWidth ArithmeticFusedOuterBinderInputs ArithmeticFusedOuterBinderStage
 ArithmeticFusedOuterBinderFrame ArithmeticFusedOuterBinderOutput ArithmeticFusedOuterBinderValidity ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedOuterBinderParent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
Local Abbreviation mx:=ArithmeticFusedOuterBinderStage.chosen. Local Abbreviation body0:=ArithmeticFusedOuterBinderInputs.point.
Local Abbreviation cx0:=ArithmeticFusedOuterBinderStage.input0. Local Abbreviation fc:=ArithmeticFusedOuterBinderInputs.ready.
Local Abbreviation loc:=ArithmeticFusedOuterBinderInputs.source. Local Abbreviation sz s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation enter:=ArithmeticFusedFutureBinderExecution.child. Local Abbreviation at0:=ArithmeticFusedFutureBinderExecution.after.
Local Abbreviation sort:=(unary TSort).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Local Ltac bounds h:=exact (ArithmeticFusedOuterBinderInputs.index h)||exact (ArithmeticFusedOuterBinderInputs.observer h).
Local Ltac supplied m:=first [exact (ArithmeticFusedOuterBinderInputs.lookup (cx0 m))|exact (ArithmeticFusedOuterBinderStage.small m)|
 exact (ArithmeticFusedOuterBinderStage.dom m)|exact (ArithmeticFusedOuterBinderStage.child_grade _ _ _ _ _ _ _ _ _ _ _ _ _ m)|bounds (cx0 m)].
Section Assembly.
Context (G:list formula) (O:parameters) (s:setup) (v:ArithmeticFusedFutureFrameEntries.frame) (w Z g:term) (p:nat->term) (Y V:term) (q:nat->term) (H0 B Vb:term).
Let child:=enter s v q. Let next:=at0 s v (p 0) Y H0.
Context (cod:derives G (body0 O child next (Succ g) (p 1) (sort (p 5)) B Vb)) (bz:derives G (Le B (sz s))).
Let range:=ArithmeticFusedOuterBinderValidity.ordinary _ _ _ _ _ _ _ _ _ cod.
Local Abbreviation ctx r:=(ArithmeticFusedFutureFamilyContext.facts r).
Local Abbreviation started r:=(ctx r ArithmeticFusedFutureFamilyContext.Started).
Definition product (m:mx G O s v w Z g false p Y V q H0):derives G (ArithmeticFusedOuterBinderInputs.goal O s v g false p).
Proof.
 pose (c:=cx0 m);pose (r:=fc c);pose proof (ArithmeticFusedOuterBinderStage.resumed _ _ _ _ _ _ _ _ _ _ _ _ _ m) as resumed.
 pose proof (and_left _ _ _ resumed) as stc.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ resumed))) as profile.
 pose proof (ArithmeticFusedOuterBinderValidity.ordinary _ _ _ _ _ _ _ _ _ (ArithmeticFusedOuterBinderStage.dom m)) as d.
 pose (fact0:=fun op xs=>ArithmeticFusedFutureSourceMemory.source_fact G s v op xs (ctx r ArithmeticFusedFutureFamilyContext.OriginModel) (started r)).
 pose (ga:=fact0 _ _ (loc c DomainGrade));pose (gb:=fact0 _ _ (loc c RangeGrade));pose (gc:=fact0 _ _ (loc c FormGrade));pose (max0:=fact0 _ _ (loc c FormMaximum)).
 eapply (ArithmeticFusedOuterBinderOutput.finish G O s v _ _ false (p 0) (p 1) Zero Y B Zero H0 (p 7));[exact (started r)| | |].
 - unfold ArithmeticFusedOuterBinderOutput.parts;apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ d)))|].
   apply and_intro;[exact (ArithmeticFusedOuterBinderStage.target_shift _ _ _ _ _ _ _ _ _ _ _ _ _ m)|].
   apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ range)))|apply eq_reflexivity].
 - exact (ArithmeticFusedFutureGuardedParent.product G s v w (p 0) Y H0 q (ArithmeticFusedFutureFamilyContext.width_eq r) (ArithmeticFusedFutureFamilyContext.bound_eq r) (ArithmeticFusedFutureFamilyContext.price_eq r)
   (ctx r ArithmeticFusedFutureFamilyContext.Funding) (started r) (ctx r ArithmeticFusedFutureFamilyContext.Retained)
   (ctx r ArithmeticFusedFutureFamilyContext.SourceFloor) (ctx r ArithmeticFusedFutureFamilyContext.Profile) (ctx r ArithmeticFusedFutureFamilyContext.Window)
   (ArithmeticFusedOuterBinderStage.fresh m) (ArithmeticFusedOuterBinderStage.shift m) stc (ArithmeticFusedOuterBinderStage.small m)
   (p 1) B Vb V (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (ArithmeticFusedOuterBinderStage.source_typing _ _ _ _ _ _ _ _ _ c _ _ (loc c ParentType)) d range ga gb gc max0 bz).
 - eapply ArithmeticFusedOuterBinderValidity.product with (s:=s) (v:=v) (w:=w) (Z:=Z) (A:=p 0) (b:=p 1) (a:=p 3) (i:=p 4)
     (l:=p 5) (j:=p 6) (Va:=V) (Vb:=Vb) (q:=q) (H0:=H0) (cv:=p 8);
   first [exact r|supplied m|exact stc|solve [field profile]|exact ga|exact gb|exact gc|exact max0|exact cod|exact bz].
Defined.
Definition abstraction (m:mx G O s v w Z g true p Y V q H0) u Vu (bu:derives G (Le u (sz s)))
 (br:derives G (body0 O child next (Succ g) (p 2) (p 1) u Vu)):derives G (ArithmeticFusedOuterBinderInputs.goal O s v g true p).
Proof.
 pose (c:=cx0 m);pose (r:=fc c);pose proof (ArithmeticFusedOuterBinderStage.resumed _ _ _ _ _ _ _ _ _ _ _ _ _ m) as resumed.
 pose proof (and_left _ _ _ resumed) as stc.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ resumed))) as profile.
 pose proof (ArithmeticFusedOuterBinderValidity.ordinary _ _ _ _ _ _ _ _ _ (ArithmeticFusedOuterBinderStage.dom m)) as d.
 pose proof (ArithmeticFusedOuterBinderValidity.ordinary _ _ _ _ _ _ _ _ _ br) as body.
 pose (fact0:=fun op xs=>ArithmeticFusedFutureSourceMemory.source_fact G s v op xs (ctx r ArithmeticFusedFutureFamilyContext.OriginModel) (started r)).
 pose (ga:=fact0 _ _ (loc c DomainGrade));pose (gb:=fact0 _ _ (loc c RangeGrade)).
 eapply (ArithmeticFusedOuterBinderOutput.finish G O s v _ _ true (p 0) (p 1) (p 2) Y B u H0 Zero);[exact (started r)| | |].
 - unfold ArithmeticFusedOuterBinderOutput.parts;apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ d)))|].
   apply and_intro;[exact (ArithmeticFusedOuterBinderStage.target_shift _ _ _ _ _ _ _ _ _ _ _ _ _ m)|].
   apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ range)))|exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ body)))].
 - exact (ArithmeticFusedFutureGuardedParent.abstraction G s v w (p 0) Y H0 q (ArithmeticFusedFutureFamilyContext.width_eq r) (ArithmeticFusedFutureFamilyContext.bound_eq r) (ArithmeticFusedFutureFamilyContext.price_eq r)
   (ctx r ArithmeticFusedFutureFamilyContext.Funding) (started r) (ctx r ArithmeticFusedFutureFamilyContext.Retained)
   (ctx r ArithmeticFusedFutureFamilyContext.SourceFloor) (ctx r ArithmeticFusedFutureFamilyContext.Profile) (ctx r ArithmeticFusedFutureFamilyContext.Window)
   (ArithmeticFusedOuterBinderStage.fresh m) (ArithmeticFusedOuterBinderStage.shift m) stc (ArithmeticFusedOuterBinderStage.small m)
   (p 1) (p 2) B u Vb Vu V (p 3) (p 4) (p 5) (p 6) (ArithmeticFusedOuterBinderStage.source_typing _ _ _ _ _ _ _ _ _ c _ _ (loc c ParentType)) d range body ga gb bz bu ltac:(field profile)).
 - eapply ArithmeticFusedOuterBinderValidity.abstraction with (s:=s) (v:=v) (w:=w) (Z:=Z) (A:=p 0) (b:=p 1) (a:=p 3) (i:=p 4)
     (l:=p 5) (j:=p 6) (Va:=V) (Vb:=Vb) (q:=q) (H0:=H0) (t:=p 2) (V:=Vu);
   first [exact r|supplied m|exact stc|solve [field profile]|exact ga|exact gb|exact cod|exact br|exact bz|exact bu].
Defined.
End Assembly.
End ArithmeticFusedOuterBinderParent.
Print Assumptions ArithmeticFusedOuterBinderParent.product.
Print Assumptions ArithmeticFusedOuterBinderParent.abstraction.
