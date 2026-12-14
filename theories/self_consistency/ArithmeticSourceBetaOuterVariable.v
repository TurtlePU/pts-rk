(** Re-entry of both actual beta endpoints when its body is an outer variable. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame
 ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticSourceBetaSelection ArithmeticSourceBinderTrip ArithmeticSourceBinderPass ArithmeticSourceLocations ArithmeticSourceBetaChildren
 ArithmeticSelectedSourceHistories ArithmeticSelectedSubstitutionLeaves ArithmeticSortEndpointTyping ArithmeticFusedSpineSortResult ArithmeticTypedSourceLeafPackets ArithmeticTypingLeafValues
 ArithmeticAuxiliaryTypingConstructors ArithmeticTypingContext ArithmeticPairDeductions ArithmeticCallBounds ArithmeticOperationLeaves ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceLocalSweeps ArithmeticBoundedDigits ArithmeticTypedModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceVariableRank ArithmeticSourceBetaGuard ArithmeticSourceBetaWindow
 ArithmeticFundedDeclarationLookup ArithmeticRetainedVariableLookup ArithmeticOuterVariableEndpoint ArithmeticSelectedVariableClassifier ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceImageContext
 ArithmeticSourceStageUse ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceLocalWindows ArithmeticSourceStageSelection ArithmeticSourcePremiseInduction.
Module ArithmeticSourceBetaOuterVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw P op xs:=(ArithmeticCheckerFacts.fact (syntax_table P) (Succ(syntax_bound P)) op xs).
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation var:=(unary TVar).
Local Abbreviation zero_sort:=(srt(nc 0)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation result:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition with_lookup G e a b c r d i k w p wa wc wt wx v q j h u z sc index U0 h0 hv (B:ArithmeticSourceBetaSelection.basis G e a b c r d i k w p wa wc wt wx)
 (Digit:derives G (ArithmeticBoundedDigits.digitF (e 6)(e 5)(ArithmeticTypedSourceLocalSweeps.final w (p 12)) v)) (F:derives G (ArithmeticParallelPassBounds.ready v q))
 (E:derives G (Eq (wt 7) (var sc))) (IV:derives G (raw (at_model w) Natural [sc;Succ index]))
 (LU:derives G (lookup (at_model w) (p 3) index U0)) (NU:derives G (norm (at_model w) (p 2) U0))
 (SU:derives G (sorted (at_model w) (p 2)(p 3) U0 h0 hv)) (U:derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j)) (Z:derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h)):
 derives G (result (at_model b) (p 2)(p 3) u z (p 13)).
Proof.
 destruct B as [tr o bg rr da dc dt dx];pose (P:=at_model w);pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid;pose proof (ArithmeticSourceBinderTrip.last tr) as out0.
 assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 assert (MQ:derives G (conditions (at_model b))) by (eapply and_left;do 2 eapply and_right;eapply and_left;exact out0).
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p tr o bg) as win.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ (ArithmeticSourceBinderTrip.segment tr) paid out0 win Digit) as costs.
 pose (n:=p 2);pose (D:=p 3).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P n D (p 5)(p 11) wa M da) as ia.
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ n)(ext D (wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as it.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dx ia) as ix.
 eapply (ArithmeticOuterVariableEndpoint.at_declaration G P (at_model b)(ArithmeticTypedSourceParallelContractum.shared v q) v n D (wa 7) U0 (wc 7)(wx 7)(wt 7)(p 11)(p 12) h0 hv (p 13) sc index j h (p 12) u z).
 all:first [exact M|exact MQ|exact (ArithmeticSourceBinderPass.in_last tr)|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F)|get costs|exact E|exact IV|exact LU|exact NU|exact SU
 |eapply ArithmeticTypedSourceImages.typed;first [exact ia|exact ic|exact it]|eapply ArithmeticTypedSourceImages.normal_value;exact ia
 |eapply (ArithmeticSourceStageUse.original G e w);[get bg|exact paid|get bg]|eapply and_right;first [exact U|exact Z]
 |eapply transitive;[apply (height_monotone 384 1100);lia|eapply transitive;[do 2 eapply and_right;exact costs|first [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]]]].
Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z sc index (B:ArithmeticSourceBetaSelection.basis G e a b c r d i k w p wa wc wt wx)
 (Digit:derives G (ArithmeticBoundedDigits.digitF (e 6)(e 5)(ArithmeticTypedSourceLocalSweeps.final w (p 12)) v)) (F:derives G (ArithmeticParallelPassBounds.ready v q))
 (E:derives G (Eq (wt 7) (var sc))) (IV:derives G (raw (at_model w) Natural [sc;Succ index]))
 (Guard:derives G (ArithmeticSourceBetaSelection.guard true e c p)) (U:derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j)) (Z:derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h)):
 derives G (result (at_model b) (p 2)(p 3) u z (p 13)).
Proof.
 pose proof B as base;destruct B as [tr o bg rr da dc dt dx];pose (P:=at_model w);pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid.
 assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ (p 2))(ext (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as it.
 assert (T:derives G (typing P (Succ (p 2))(ext (p 3)(wa 7))(var sc)(wc 7))) by
 (eapply ArithmeticFactTransport.transport;[|eapply ArithmeticTypedSourceImages.typed;exact it];fields).
 pose proof (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ M IV T) as vk.
 pose proof (ArithmeticTypedSourceVariableRank.coordinates G (e 0)(e 1) c ArithmeticTypedSourceContextOrigin.equal_case (p 0)(p 1) _ (p 2)
 ltac:(get bg) ltac:(get o) ltac:(get bg)) as bounds.
 assert (sel:derives G (ArithmeticFundedDeclarationLookup.furnished P c (p 2)(p 3) index)).
 { eapply (ArithmeticFundedDeclarationLookup.select G P c (e 0)(e 1)(p 2)(p 1)(p 3) index);
 [get bg|eapply and_right;exact Guard|eapply and_left;exact bounds|eapply and_right;exact bounds|eapply and_left;exact Guard|
 apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact vk|].
 eapply ArithmeticTypedSourceImageContext.prefix_up;[exact (ArithmeticSourceBinderPass.in_body tr)|apply (ArithmeticSourceBinderPass.domain_prefix tr);get bg]. }
 eapply ArithmeticFundedDeclarationLookup.observe;[exact sel|];intros J f U0 h0 hv mv l0 nf0 su;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose proof (ArithmeticSourceBetaSelection.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv base) as movedbasis.
 eapply (with_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rename_term f v) (ArithmeticSourcePremiseInduction.acted f q) (rename_term f j)(rename_term f h)(rename_term f u)(rename_term f z)(rename_term f sc)(rename_term f index) U0 h0 hv movedbasis);[ | | | |exact l0|exact nf0|exact su| |].
 - pose proof (mv _ Digit) as z0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedSourceLocalWindows.final_ren in z0;exact z0.
 - pose proof (mv _ F) as z0;rewrite ArithmeticParallelPassBounds.ready_rename in z0;exact z0.
 - pose proof (mv _ E) as z0;cbn [rename_formula] in z0;rewrite ArithmeticArgumentPruning.unary_rename in z0;exact z0.
 - pose proof (mv _ IV) as z0;rewrite ArithmeticCheckerFacts.fact_rename in z0;exact z0.
 - pose proof (mv _ U) as z0;rewrite ArithmeticSelectedSourceHistories.seen_ren in z0;exact z0.
 - pose proof (mv _ Z) as z0;rewrite ArithmeticSelectedSourceHistories.seen_ren in z0;exact z0.
Qed.
End ArithmeticSourceBetaOuterVariable.
Print Assumptions ArithmeticSourceBetaOuterVariable.beta.
