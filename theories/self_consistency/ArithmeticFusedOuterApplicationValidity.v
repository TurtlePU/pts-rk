(** Reprice the five selected child points on the frozen application row.
    The extended lookup state is built from its own domain computation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticFusedFramedNormal
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderExecution ArithmeticFusedFutureWindow
 ArithmeticFusedFutureApplicationInputs ArithmeticFusedFutureApplicationOutputs ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedQuotation
 ArithmeticFusedFramedFunding ArithmeticFusedCapturedNumerics ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudgetBinder
 ArithmeticFusedIndexedSlots ArithmeticFusedIndexedProductOutput ArithmeticFusedTerminalProductGrades ArithmeticFusedOuterBinderPrices
 ArithmeticFusedIndexedApplicationInputs ArithmeticFusedIndexedNestedNeutralApplication ArithmeticFusedPathAnnotation
 ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationBinder ArithmeticFusedOuterApplicationNamed
 ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationReadback.
Module ArithmeticFusedOuterApplicationValidity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Local Abbreviation ats:=ArithmeticFusedFutureApplicationOutputs.at_setup. Local Abbreviation atf:=ArithmeticFusedFutureApplicationOutputs.at_frame.
Local Abbreviation classified:=ArithmeticFusedFutureApplicationOutputs.target_type. Local Abbreviation inp:=ArithmeticFusedOuterApplicationReadback.args0.
Local Abbreviation sel:=ArithmeticFusedOuterApplicationReadback.selected. Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation world:=ArithmeticFusedOuterBinderPrices.world. Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)). Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation norm:=ArithmeticFusedPathAnnotation.normal. Local Abbreviation valid:=ArithmeticFusedIndexedSlots.result.
Local Abbreviation pi:=(binary TPi). Local Abbreviation facts:=ArithmeticFusedFutureFamilyContext.facts.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Section Application.
Context (G:list formula) (X:request) (u V q:nat->term) (H B VB:term) (b:named G X u V q H B VB).
Let s:=physical X. Let v:=current X. Let p:=assignment X. Let O:=observer X. Let g:=grade X.
Let point:=ArithmeticFusedOuterApplicationReadback.local_point _ _ _ _ _ _ _ _ b.
Let same:=ArithmeticFusedOuterApplicationReadback.classifier_eq _ _ _ _ _ _ _ _ b.
Let l:=locals (chosen b). Let r:=prepared l. Let ready:=frame0 r. Let started:=facts ready ArithmeticFusedFutureFamilyContext.Started.
Let low:=abs0 O g. Let high:=abs0 O (Succ g).
Let vd i:=atf s v (inp p) (u 0) H i.
Definition indexed i:derives G (valid (worlds s v) (seed s) high (depth (vd i)) (context (vd i)) (sel u B i) (sel V VB i)).
Proof.
 destruct i;first [
  exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (point 0 ltac:(lia))))))|
  exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (range0 b)))))|
  exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (point 1 ltac:(lia))))))|
  exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (point 2 ltac:(lia))))))|
  exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (point 3 ltac:(lia))))))].
Defined.
Definition budget i:=match i with Range=>Succ low|_=>low end.
Definition frozen i:derives G (valid (world s v) (seed s) (budget i) (depth (vd i)) (context (vd i)) (sel u B i) (classified (inp p) (sel u B) i)).
Proof.
 eapply (ArithmeticFusedOuterBinderPrices.from_physical G s v (width0 X) (box X) ready).
 eapply (ArithmeticFusedTerminalProductGrades.validity G (worlds s v) (seed s) (budget i) high).
 - pose proof (ArithmeticFusedPrepaidBudgetBinder.next_grade G O g) as next.
   destruct i;first [exact next|eapply transitive;[apply successor_right,reflexive|exact next]].
 - eapply ArithmeticFusedIndexedProductOutput.transport;[apply eq_reflexivity|apply symmetry;exact (same i)|exact (indexed i)].
Defined.
Definition low_normal t x (run:derives G (replaced (K s) (Succ Zero) (depth v) (env v) t x)):derives G (norm (target s) (depth v) x).
Proof.
 pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v started).
 eapply (ArithmeticFusedFramedNormal.relative_normal G (K s) (target s));[apply and_intro;
  [apply (ArithmeticFusedFutureGuardedQuotation.compact_bound G false s)|apply (ArithmeticFusedFutureGuardedQuotation.compact_bound G true s)]|
  exact mk|exact (ArithmeticFusedFutureWindow.prefix G s v started)|].
 eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|exact run|field (facts ready ArithmeticFusedFutureFamilyContext.Profile)].
Defined.
Let full:=ArithmeticFusedOuterApplicationReadback.extend p u H B.
Let args:=ArithmeticFusedIndexedNestedNeutralApplication.terms O s v g (u 1) full.
Definition children:derives G (ArithmeticFusedIndexedApplicationInputs.children (world s v) args).
Proof.
 pose (c:=scene r).
 pose (st:=ArithmeticFusedOuterApplicationFamily.lookup c).
 pose (ext:=ArithmeticFusedOuterApplicationBinder.lifted _ _ _ _ _ _ _ _ _ _ _ _ _ c (horizon X) (insertion0 X)
 (Succ g) (u 0) (V 0) ready (point 0 ltac:(lia))).
 pose (ff:=fun i hi=>ArithmeticFusedOuterBinderPrices.fits _ _ _ _ _ ready (u i) (and_left _ _ _ (values l i hi))).
 pose (pf:=ArithmeticFusedOuterBinderPrices.fits _ _ _ _ _ ready (V 1) (and_left _ _ _ (and_right _ _ _ (values l 1 ltac:(lia))))).
 pose (outputs:=ArithmeticFusedOuterApplicationReadback.outputs _ _ _ _ _ _ _ _ b).
 assert (normals:forall i, i<>Range->derives G (norm (target s) (depth v) (sel u B i))).
 { intros i ne;destruct i;try contradiction;eapply low_normal;
   first [field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Domain))))|
    field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Function))))|
    field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Argument))))|
    field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (outputs Classifier))))]. }
 pose (product_nf:=low_normal _ _ (ArithmeticFusedOuterApplicationReadback.product_call _ _ _ _ _ _ _ _ b)).
 unfold ArithmeticFusedIndexedApplicationInputs.children,ArithmeticFusedIndexedApplicationInputs.sorted.
 repeat first [exact st|exact ext|exact (frozen Domain)|exact (frozen Range)|exact (frozen Function)|exact (frozen Argument)|exact (frozen Classifier)|
 exact (ff 0 ltac:(lia))|exact (ff 2 ltac:(lia))|exact (ff 3 ltac:(lia))|solve [eapply left_equality;[apply symmetry;exact (same Function)|exact pf]]|
 exact (normals Domain ltac:(discriminate))|exact (normals Function ltac:(discriminate))|exact (normals Argument ltac:(discriminate))|
 exact (normals Classifier ltac:(discriminate))|exact product_nf|
 solve [eapply transitive;[apply ArithmeticAdditionOrder.monotone;[apply successor_right,reflexive|apply reflexive]|
 exact (ArithmeticFusedOuterBinderPrices.span _ _ _ _ _ ready)]]|apply and_intro].
Defined.
End Application.
End ArithmeticFusedOuterApplicationValidity.
Print Assumptions ArithmeticFusedOuterApplicationValidity.children.
