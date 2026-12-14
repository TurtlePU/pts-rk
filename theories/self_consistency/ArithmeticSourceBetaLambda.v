(** Lambda-body beta reduces to three typed children of the two original,
    synchronized residual histories. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticSourceBetaSelection ArithmeticSourceTypedEndpoint ArithmeticTypedSourceLocalSweeps ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories ArithmeticBoundedDigits
 ArithmeticSourcePremiseInduction ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceLocalWindows ArithmeticVariableIndexObservation ArithmeticSourceBetaOuterVariable
 ArithmeticSourceBetaSelectedVariable ArithmeticSourceBetaSort ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame ArithmeticSourceBinderTrip ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticBetaProductTyping ArithmeticSourceBetaLeafCases ArithmeticTypedSourceProductTyping ArithmeticSelectedCodomainLeaves ArithmeticFactTransport
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticSourceBinderPass ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedModelSyntax ArithmeticTypedSourceParallelContractum.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBetaProductClassifier ArithmeticProductEndpointTyping ArithmeticProductResidualHistories ArithmeticFusedCompactVariableOrigin
 ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticDiscreteOrder ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax ArithmeticParallelPassObservation
 ArithmeticSourceTypedEndpoint ArithmeticFusedZeroFrameWitnesses ArithmeticGreedyProductProjection ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticLambdaClassifierComponents ArithmeticPairedBinderHistories ArithmeticPairedLambdaEndpoint ArithmeticSourceBetaCommonRoom ArithmeticSourceStageUse.
Module ArithmeticSourceBetaLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation components:=ArithmeticTypedSourceProductTyping.components.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation source_node:=ArithmeticProductResidualHistories.branches.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation frame0:=ArithmeticParallelPassObservation.frame.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticParallelPassBounds.raw ArithmeticParallelPassBounds.runs.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation src:=ArithmeticLambdaClassifierComponents.source.
Local Abbreviation pair:=ArithmeticPairedBinderHistories.witness.
Definition children:=forall G e a b c r d i k w p wa wc wt wx v q j h u z A body C ca av cb bv left right ls rs,
 obs G e a b c r d i k w p wa wc wt wx v q j h u z->
 derives G (Eq (wt 7)(Lam A body))->derives G (Eq (wc 7)(Pi A C))->
 derives G (src (at_model w) (Succ(p 2))(extend (p 3)(wa 7)) A body C (p 14) ca av cb bv)->
 derives G (frame0 left)->derives G (frame0 right)->
 derives G (pair (share v q 2)(share v q 1) left right (p 2)(wx 7) A body C u z (p 12) ls rs)->
 derives G (ArithmeticPairedLambdaEndpoint.children (at_model b)(p 2)(p 3) ls rs ca cb).
Local Ltac obs_move G m O:=constr:(ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
Local Ltac eq_move m E:=let xx:=fresh in pose proof (m _ E) as xx;cbn [rename_formula] in xx;rewrite ArithmeticBinaryConstructors.binary_rename in xx;exact xx.
Definition numeric G e a b c r d i k w p wa wc wt wx v q j h u z (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G (raw (at_model w) Natural [p 13;p 14]).
Proof. destruct O as [[tr o bg rr da dc dt dx] gr L F H K];eapply (ArithmeticSourceStageUse.original G e w);[get bg|exact (ArithmeticSourceBinderTrip.body_paid tr)|get bg]. Qed.
Definition with_grades (step:children) G e a b c r d i k w p wa wc wt wx v q j h u z A body C ca av cb bv
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z) (E:derives G (Eq (wt 7)(Lam A body))) (EC:derives G (Eq (wc 7)(Pi A C)))
 (S0:derives G (src (at_model w) (Succ(p 2))(extend (p 3)(wa 7)) A body C (p 14) ca av cb bv)):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof O as copy0;destruct copy0 as [base gr L fr H K].
 eapply (ArithmeticPairedBinderHistories.project G (share v q)(p 2)(wx 7)(wt 7)(wc 7) A body C u z (p 12) j h);
 [exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr)|exact E|exact EC|eapply and_right;exact H|eapply and_right;exact K|].
 intros J f left right ls rs m fl fr0 both;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 let X:=obs_move G m O in pose proof X as child.
 cbn [ArithmeticTypedSourceParallelContractum.shared List.nth] in both;rewrite ArithmeticParallelPassBounds.raw_rename in both.
 pose proof (m _ S0) as src0;rewrite ArithmeticLambdaClassifierComponents.source_ren,ArithmeticBinaryConstructors.binary_rename,at_model_rename in src0.
 pose proof (step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f body)(rn f C)(rn f ca)(rn f av)(rn f cb)(rn f bv) left right ls rs child ltac:(eq_move m E) ltac:(eq_move m EC) src0 fl fr0 both) as ty0.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ child) as room.
 pose proof (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ child) as bounds0.
 pose proof (numeric _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ child) as nv.
 eapply ArithmeticPairedLambdaEndpoint.finish;[exact room|exact src0|exact both|exact nv|exact bounds0|exact ty0].
Qed.
Definition input P n D A body T c:=And (typing P n D (Lam A body) T) (And (norm P n (Lam A body)) (And (typing P n D T (srt c)) (norm P n T))).
Definition original G e a b c r d i k w p wa wc wt wx v q j h u z A body (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z) (E:derives G (Eq (wt 7)(Lam A body))):
 derives G (input (at_model w)(Succ(p 2))(extend (p 3)(wa 7)) A body (wc 7)(p 13)).
Proof.
 destruct O as [[tr o bg rr da dc dt dx] g L F H K];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid.
 pose (P:=at_model w);assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ (p 2))(extend (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as bt.
 apply and_intro;[|apply and_intro;[|apply and_intro;[eapply ArithmeticTypedSourceImages.typed;exact ic|eapply ArithmeticTypedSourceImages.normal_value;exact ic]]];eapply ArithmeticFactTransport.transport;
 [|eapply ArithmeticTypedSourceImages.typed;exact bt| |eapply ArithmeticTypedSourceImages.normal_value;exact bt];repeat first [split|exact tt|exact E|apply eq_reflexivity].
Qed.
Definition at_product (step:children) G e a b c r d i k w p wa wc wt wx v q j h u z A body C (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(Lam A body))) (EC:derives G (Eq (wc 7)(Pi A C))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof (original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A body O E) as src0.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room;destruct room as [M _ _ _ _ _ _ _ _].
 pose proof (numeric _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as nv.
 eapply (ArithmeticLambdaClassifierComponents.at_product G (at_model w)(Succ(p 2))(extend (p 3)(wa 7)) A body (wc 7) C (p 13)(p 14));[exact M|get src0|get src0|get src0|get src0|exact nv|exact EC|].
 intros J f ca av cb bv m S0;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 let X:=obs_move G m O in pose proof X as child.
 eapply (with_grades step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f body)(rn f C) ca av cb bv child);[eq_move m E|eq_move m EC|rewrite ArithmeticBinaryConstructors.binary_rename in S0;exact S0].
Qed.
Theorem lambda (step:children) G e a b c r d i k w p wa wc wt wx v q j h u z A body (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(Lam A body))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof (original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A body O E) as src0.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room;destruct room as [M _ _ _ _ _ _ _ _].
 eapply ArithmeticLambdaClassifierComponents.choose;[exact M|get src0|get src0|];intros J f C m ec;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 let X:=obs_move G m O in pose proof X as child.
 eapply (at_product step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f body) C child);[eq_move m E|exact ec].
Qed.
End ArithmeticSourceBetaLambda.
Print Assumptions ArithmeticSourceBetaLambda.lambda.
