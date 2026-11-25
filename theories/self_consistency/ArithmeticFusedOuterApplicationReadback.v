(** Recover the compact classifier square from the five computed child
    points and the original read/substitute/read rows of this application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticSupportedLiftResult ArithmeticSupportedEnvironmentComparison ArithmeticFusedFuturePhysicalShift ArithmeticFusedFutureTypedBinder
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureApplicationInputs
 ArithmeticFusedFutureApplicationOutputs ArithmeticFusedOuterBinderValidity ArithmeticFusedPrepaidBudgetScale ArithmeticWorkerConstructionSetup
 ArithmeticFusedOuterApplicationChildren ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationWindow ArithmeticFusedOuterApplicationBinder
 ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed ArithmeticFusedIndexedNestedNeutralSupply.
Module ArithmeticFusedOuterApplicationReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Abbreviation facts:=ArithmeticFusedFutureFamilyContext.facts. Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation rr s v:=(replaced (K s) (Succ Zero) (depth v) (env v)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition args0 (p:nat->term) i:=p (match i with 0=>4|1=>5|2=>2|3=>3|4=>6|5=>9|6=>10|7=>11|_=>12 end).
Definition selected (u:nat->term) B i:=match i with Domain=>u 0|Function=>u 1|Argument=>u 2|Classifier=>u 3|Range=>B end.
Definition extend (p u:nat->term) H B i:=match i with 15=>u 0|16=>H|17=>B|18=>u 2|19=>u 3|_=>p i end.
Section Results.
Context (G:list formula) (X:request) (u V q:nat->term) (H B VB:term) (b:named G X u V q H B VB).
Let s:=physical X. Let v:=current X. Let p:=assignment X. Let O:=observer X.
Let rich_grade:=abs0 O (Succ (grade X)). Let l:=locals (chosen b). Let r:=prepared l. Let fr:=frame0 r.
Let started:=facts fr ArithmeticFusedFutureFamilyContext.Started.
Definition local_point i (hi:i<4):derives G (point X i (u i) (V i)).
Proof. exact (and_right _ _ _ (and_right _ _ _ (values l i hi))). Defined.
Definition outputs i:derives G (ArithmeticFusedFutureApplicationOutputs.output s v (args0 p) q (u 0) H i (selected u B i) (selected V VB i)).
Proof.
 destruct i;apply (ArithmeticFusedOuterBinderValidity.ordinary G O _ _ rich_grade);
 first [exact (local_point 0 ltac:(lia))|exact (range0 b)|exact (local_point 1 ltac:(lia))|
 exact (local_point 2 ltac:(lia))|exact (local_point 3 ltac:(lia))].
Defined.
Definition lifted:derives G (ArithmeticSupportedLiftResult.shifted (interpretation s) (env v) H).
Proof.
 eapply (ArithmeticFusedFuturePhysicalShift.target G s v (width0 X) (p 4) (u 0) H (remaining v) (insertion v) q);
 [exact started|unfold s;rewrite <-(ArithmeticFusedFutureFamilyContext.width_eq fr);exact (facts fr ArithmeticFusedFutureFamilyContext.Funding)|
 exact (facts fr ArithmeticFusedFutureFamilyContext.Profile)|exact (facts fr ArithmeticFusedFutureFamilyContext.SourceFloor)|exact (fresh (chosen b))|].
 apply and_intro;[exact (and_left _ _ _ (shift (chosen b)))|].
 eapply (ArithmeticSupportedEnvironmentComparison.environment true);exact (and_right _ _ _ (shift (chosen b))).
Defined.
Definition classifier_eq i:derives G (Eq (ArithmeticFusedFutureApplicationOutputs.target_type (args0 p) (selected u B) i) (selected V VB i)).
Proof. exact (ArithmeticFusedFutureApplicationOutputs.classifier_value G s v (args0 p) q H (selected u B) (selected V VB)
 (ArithmeticFusedFutureGuardedCompletion.target_model G s v started) lifted outputs i). Defined.
Definition function_call:derives G (rr s v (p 2) (u 1)).
Proof. field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Function)))). Defined.
Definition product_call:derives G (rr s v (pi (p 4) (p 5)) (pi (u 0) B)).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Function)))))) as raw.
 eapply ArithmeticFactTransport.transport;[|exact raw].
 do 4 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact (classifier_eq Function)|exact tt].
Defined.
Definition physical_data:derives G (ArithmeticFusedIndexedNestedNeutralSupply.data s v q (extend p u H B)).
Proof.
 pose (c:=scene r). pose (h:=ArithmeticFusedOuterApplicationFamily.source c). pose (e:=ArithmeticFusedOuterApplicationFamily.earlier c).
 pose (ty:=ArithmeticFusedOuterApplicationWindow.typed _ _ _ _ _ _ _ _ _ _ _ _ _ c).
 pose (ori:=ArithmeticFusedOuterApplicationChildren.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e h).
 unfold ArithmeticFusedIndexedNestedNeutralSupply.data;cbn [extend].
 apply and_intro;[exact (fresh (chosen b))|apply and_intro;[exact (shift (chosen b))|]].
 assert (ar:arity v=p 0) by exact (ArithmeticFusedOuterApplicationFamily.arity_eq c).
 assert (dc:domain v=p 1) by exact (ArithmeticFusedOuterApplicationFamily.domain_eq c).
 apply and_intro;[rewrite ar,dc;exact (ty Function)|apply and_intro;[rewrite ar,dc;exact (ty Argument)|]].
 apply and_intro;[exact (ArithmeticFusedOuterApplicationBinder.range_typed _ _ _ _ _ _ _ _ _ _ _ _ _ c)|].
 apply and_intro;[exact (ArithmeticFusedOuterApplicationFamily.normalized c)|].
 apply and_intro;[rewrite ar;exact (ori ArithmeticFusedOuterApplicationChildren.ReadArgument)|].
 apply and_intro;[exact (ArithmeticFusedOuterApplicationChildren.outside h ArithmeticFusedOuterApplicationChildren.Substitution)|].
 apply and_intro;[rewrite ar;exact (ori ArithmeticFusedOuterApplicationChildren.ReadType)|].
 apply and_intro;[exact product_call|apply and_intro];
 first [field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Argument))))|
 field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Classifier))))].
Defined.
End Results.
End ArithmeticFusedOuterApplicationReadback.
Print Assumptions ArithmeticFusedOuterApplicationReadback.physical_data.
