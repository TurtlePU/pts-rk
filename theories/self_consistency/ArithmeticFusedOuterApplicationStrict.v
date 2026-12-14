(** Re-enter a computed lambda using the three strict original rows of the
    selected application. The body request retains the original caller and
    its actual insertion table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureApplicationInputs ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticFusedOuterBinderInputs ArithmeticFusedIndexedMemoryResult
 ArithmeticFusedIndexedNestedStrict ArithmeticFusedIndexedNestedRequest ArithmeticFusedMemoryCall ArithmeticFusedOuterApplicationFamily
 ArithmeticFusedOuterApplicationWindow ArithmeticFusedOuterApplicationBinder ArithmeticFusedOuterApplicationChildren
 ArithmeticFusedOuterApplicationNamed ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationReadback ArithmeticFusedOuterApplicationDispatch.
Module ArithmeticFusedOuterApplicationStrict.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (Domain, Range, Function, Argument, Classifier).
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation tm:=ArithmeticFusedOuterApplicationChildren.tm. Local Abbreviation ty:=ArithmeticFusedOuterApplicationChildren.ty.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed. Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Ltac field z:=first [exact z|exact (and_left _ _ _ z)|let b:=constr:(and_right _ _ _ z) in field b].
Definition call X (u:nat->term) B ann h y:=let p:=assignment X in
 ArithmeticFusedIndexedNestedRequest.Call (remaining (caller X)) (insertion (caller X)) (grade X)
 (p 2)(p 3)(p 4)(p 5) ann h (u 2)(u 0) B (Succ Zero) (p 6) y (u 3).
Section Strict.
Context (G:list formula) (X:request) (u V q:nat->term) (H B VB ann h y:term) (b:named G X u V q H B VB)
 (paid:derives G (ArithmeticFusedOuterApplicationDispatch.paid X)) (literal:derives G (Eq (u 1) (lam ann h))).
Let s:=physical X. Let v:=current X. Let p:=assignment X. Let O:=observer X. Let g:=grade X.
Let l:=locals (chosen b). Let r:=prepared l. Let ready:=frame0 r. Let original:=scene r.
Let obs:=ArithmeticFusedOuterApplicationReadback.outputs _ _ _ _ _ _ _ _ b.
Let terms:=call X u B ann h y.
Definition row i (hi:i<4):derives G (ArithmeticFusedOuterBinderInputs.result O s v (Succ g) (tm p (kind i)) (ty p (kind i))).
Proof.
 pose (value:=values l i hi).
 eapply (ArithmeticFusedIndexedMemoryResult.introduce _ _ _ _ _ _ _ _ _ _ _ (u i) (V i));
 [exact (and_left _ _ _ value)|exact (and_left _ _ _ (and_right _ _ _ value))|exact (and_right _ _ _ (and_right _ _ _ value))].
Defined.
Definition run (goal:formula)
 (step:ArithmeticFusedMemoryCall.inputs G O s v (u 0) B (u 2)->
 derives G (ArithmeticFusedIndexedNestedRequest.operand O s v terms)->
 derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (p 2) (pi (p 4)(p 5)) (lam ann h) (pi (u 0) B))->
 derives G (ArithmeticFusedIndexedNestedRequest.origin0 O s v terms)->derives G goal):derives G goal.
Proof.
 pose (rs:=ArithmeticFusedOuterApplicationReadback.physical_data _ _ _ _ _ _ _ _ b).
 pose (root:=ArithmeticFusedOuterApplicationFamily.source original).
 pose (fun_call:=ArithmeticFusedOuterApplicationReadback.function_call _ _ _ _ _ _ _ _ b).
 assert (rf:derives G (replaced (K s) (Succ Zero) (depth v) (env v) (p 2) (lam ann h))).
 { eapply ArithmeticFactTransport.transport;[|exact fun_call].
   do 4 (split;[apply eq_reflexivity|]);split;[exact literal|exact tt]. }
 eapply (ArithmeticFusedIndexedNestedStrict.from_strict G O s v (width0 X) (box X) (seed s) (abs0 O (Succ g))
 (p 2)(p 3)(p 4)(p 5)(p 9)(p 10)(p 11)(p 12)(lam ann h)(u 0) B (u 2));
 [exact ready|exact (ArithmeticFusedOuterApplicationFamily.model original)|exact (ArithmeticFusedOuterApplicationFamily.old_width original)|
 exact (ArithmeticFusedOuterApplicationFamily.credit original)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid]|
 field rs|field rs|exact (ArithmeticFusedOuterApplicationBinder.domain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ original)|field rs|
 exact (ArithmeticFusedOuterApplicationChildren.outside root ArithmeticFusedOuterApplicationChildren.DomainGrade)|
 exact (ArithmeticFusedOuterApplicationChildren.outside root ArithmeticFusedOuterApplicationChildren.CodomainGrade)|
 exact (ArithmeticFusedOuterApplicationFamily.normalized original)|apply ArithmeticTypedEnvironment.lambda_intro|exact rf|field rs|field rs|
 field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (obs Domain))))|exact (row 1 ltac:(lia))|exact (row 2 ltac:(lia))|
 exact (row 0 ltac:(lia))|exact step].
Defined.
End Strict.
End ArithmeticFusedOuterApplicationStrict.
Print Assumptions ArithmeticFusedOuterApplicationStrict.run.
