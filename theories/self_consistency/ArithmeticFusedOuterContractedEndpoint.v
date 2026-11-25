(** Package the returned physical point in the original caller's bounded result. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureApplicationInputs ArithmeticFusedFutureComputedEntry ArithmeticFusedPrepaidBudgetScale ArithmeticFusedMemoryCall
 ArithmeticFusedIndexedNestedRequest ArithmeticFusedIndexedNestedNeutralSupply ArithmeticFusedOuterContractedReturn ArithmeticFusedOuterContractedObserve
 ArithmeticFusedOuterContractedProduct ArithmeticFusedOuterNeutralResult ArithmeticFusedOuterBinderInputs ArithmeticFusedOuterApplicationChildren
 ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationWindow ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed
 ArithmeticFusedOuterApplicationReadback ArithmeticTypedEnvironment ArithmeticBinaryConstructors ArithmeticFusedZeroApplication ArithmeticWorkerConstructionSetup ArithmeticFusedGradedLookup.
Module ArithmeticFusedOuterContractedEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection
 ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Module A:=ArithmeticFusedIndexedNestedRequest.ArithmeticFusedIndexedNestedRequest.
Module P:=ArithmeticFusedOuterContractedProduct.ArithmeticFusedOuterContractedProduct.
Module Fam:=ArithmeticFusedOuterApplicationFamily.ArithmeticFusedOuterApplicationFamily.
Module Back:=ArithmeticFusedOuterApplicationReadback.ArithmeticFusedOuterApplicationReadback.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation joint:=ArithmeticFusedFutureComputedEntry.joined. Local Abbreviation one:=(Succ Zero).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition arguments X (u:nat->term) B ann h y:=let p:=assignment X in A.Call (remaining (caller X)) (insertion (caller X)) (grade X)
 (p 2)(p 3)(p 4)(p 5) ann h (u 2)(u 0) B one (p 6) y (u 3).
Lemma caller_frame X u B ann h y:A.next (current X) (arguments X u B ann h y)=caller X.
Proof. unfold A.next,current,arguments;cbn [A.horizon A.insertion0];destruct (caller X);reflexivity. Qed.
Definition result X:=let p:=assignment X in ArithmeticFusedOuterBinderInputs.result (observer X) (physical X) (caller X) (grade X) (app (p 2)(p 3))(p 6).
Lemma result_ren X i:rename_formula i (result X)=result (move i X).
Proof. unfold result;rewrite ArithmeticFusedOuterBinderInputs.result_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Section Input.
Context (G:list formula) (X:request) (u V q:nat->term) (H B VB ann h y:term) (b:named G X u V q H B VB).
Let s:=physical X. Let v:=current X. Let p:=assignment X. Let O:=observer X.
Let l:=locals (chosen b). Let r:=prepared l. Let fr:=frame0 r. Let c:=scene r.
Let req:=arguments X u B ann h y.
Definition finish
 (paid:derives G (Le (Add (ArithmeticFusedPrepaidBudgetScale.stride O) (remaining (caller X))) (horizon X)))
 (literal:derives G (Eq (u 1) (lam ann h)))
 (sub:derives G (replaced (K s) one (depth v) (env v) (app (p 2)(p 3)) y))
 (call:ArithmeticFusedMemoryCall.inputs G O s v (u 0) B (u 2))
 (arg:derives G (A.operand O s v req))
 (fn:derives G (joint (local s v) (p 2)(pi (p 4)(p 5))(lam ann h)(pi (u 0) B)))
 (cap:derives G (A.origin0 O s v req)):derives G (result X).
Proof.
 pose (input:=Back.physical_data _ _ _ _ _ _ _ _ b).
 pose (cls:=P.classified_product G X u V q H B VB b (ArithmeticFusedZeroApplication.lambda_at _ _ _ _ (symmetry _ _ _ literal))).
 pose (old:=P.originals G X u V q H B VB b).
 pose (num:=P.numbers G X u V q H B VB b).
 pose (parent:=ArithmeticFusedOuterApplicationWindow.parent _ _ _ _ _ _ _ _ _ _ _ _ _ c).
 assert (answer:derives G (A.output O s v req)).
 { apply (ArithmeticFusedOuterContractedObserve.computed G O s v req (width0 X)(box X) fr call);[|exact cap].
   unfold ArithmeticFusedOuterContractedReturn.data;apply and_intro;[exact (Fam.bound _ _ _ _ _ _ _ _ _ _ _ _ _ c)|apply and_intro].
   - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive|exact paid].
   - apply and_intro;[exact (Fam.lookup c)|apply and_intro].
     + unfold req,v;rewrite caller_frame;exact (ArithmeticFusedFutureFamilyContext.facts (Fam.ready c) ArithmeticFusedFutureFamilyContext.Started).
     + apply and_intro;[exact fn|apply and_intro;[exact arg|apply and_intro;[exact cls|apply and_intro]]].
       * eapply (ArithmeticFusedOuterContractedReturn.class_source G s v (width0 X) (box X) (p 2)(p 3)(p 4)(p 5)(p 6)
           (p 9)(p 10)(p 11)(p 12)(lam ann h)(pi (u 0) B));
         [exact fr|exact (old Function)|exact (old Domain)|exact (old Range)|exact (old Classifier)|exact (num true)|exact (num false)|
          exact (Fam.normalized c)|exact fn|apply ArithmeticTypedEnvironment.lambda_intro].
       * apply and_intro;[exact sub|apply and_intro;[field input|]].
         exact (ArithmeticFusedIndexedNestedNeutralSupply.physical G s v (width0 X)(box X) q (Back.extend p u H B) fr input). }
 eapply (ArithmeticFusedOuterNeutralResult.pack G O s (caller X) (width0 X)(box X));[exact (Fam.ready c)|exact parent|].
 unfold A.output,req,v in answer. rewrite caller_frame in answer;exact answer.
Defined.
End Input.
End ArithmeticFusedOuterContractedEndpoint.
Print Assumptions ArithmeticFusedOuterContractedEndpoint.finish.
