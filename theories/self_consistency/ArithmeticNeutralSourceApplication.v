(** Select all original and hidden data of the neutral beta application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticNeutralScopeInputs ArithmeticNeutralDependentSquare ArithmeticNeutralRawResult ArithmeticNeutralCompletedSquare ArithmeticNeutralLiteralProduct
 ArithmeticNeutralReadbackChildren ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralProductHistory ArithmeticNeutralCommonSubstitutions ArithmeticNeutralApplicationTyping ArithmeticNeutralClassifierReadback
 ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticNormalizedApplicationOrigin ArithmeticSelectedSourceHistories ArithmeticTypedSourceImages
 ArithmeticProjectedSourceReserve ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticProductResidualHistories
 ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticSourceSubstitutionReadbackPrice ArithmeticFormulaActions.
From PTSrk.SelfConsistency Require Import ArithmeticNeutralLiteralEndpoint ArithmeticNeutralSourceOrigin ArithmeticParallelPassModels ArithmeticSourcePremiseInduction ArithmeticTypedEnvironmentSyntax.
Module ArithmeticNeutralSourceApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation raw P op vals:=(fact (syntax_table P)(Succ(syntax_bound P)) op vals).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation wt0:=ArithmeticNeutralProductHistory.raw.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation tcost:=ArithmeticNeutralTraceReadback.budget.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition child_cases:=forall G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod,
 (obs G e a b c r d i k w p wa wc wt wx v q j h u z)->(derives G (Eq (wt 7)(app f arg)))->(derives G (ready v q0))->
 (derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))->(derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))->(derives G (Not(lambda F)))->
 (derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))->(derives G (Eq cb (p 13)))->
 (derives G (model (wt0 w) R (Succ(wt0 w))))->(derives G (frm q1))->(derives G (win q1 v ar br0 (p 12)))->(sc G (Succ(p 2)) br0)->
 (derives G (Le prod (it 48 v)))->(derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))->
 derives G (ArithmeticNeutralLiteralEndpoint.smaller (at_model b)(p 2)(p 3) F V aa bb z ca cb).
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Ltac perm m O:=let z:=fresh "obs0" in pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as z;z.
Local Ltac term_eq m E:=let z:=fresh in pose proof (m _ E) as z;cbn [rename_formula] in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac nlambda m H:=let z:=fresh in pose proof (m _ H) as z;unfold Not in z;cbn [rename_formula] in z;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in z;exact z.
Local Ltac source_parts m P:=let z:=fresh in pose proof (m _ P) as z;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
Definition at_frame (step:child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du pp
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))(NL:derives G (Not(lambda F)))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))(Grade:derives G (Eq cb (p 13)))(PP:derives G (ready (it 48 v) pp)):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticNeutralLiteralProduct.at_models G e a b c r d i k w p wa wc wt wx v q j h u z pp f A B);[exact O|exact PP|get origin|].
 intros J g R q1 lift ar br0 aa bb L H prod m raw frm0 price sc0 up branches;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose proof (ArithmeticSourceBetaLeafCases.lift G e a b c r d i k w p wa wc wt wx v q j h u z J g m O) as o0.
 assert (eq0:derives J (Eq (rn g (wt 7))(app (rn g f)(rn g arg)))) by (term_eq m E).
 pose proof (m _ P0) as r0;rewrite ArithmeticParallelPassBounds.ready_rename in r0.
 pose proof (m _ HF) as hf0;rewrite ArithmeticSelectedSourceHistories.seen_ren in hf0;pose proof (m _ HA) as ha0;rewrite ArithmeticSelectedSourceHistories.seen_ren in ha0.
 assert (nl:derives J (Not(lambda(rn g F)))) by (nlambda m NL).
 pose proof (m _ origin) as src0;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in src0.
 eapply (ArithmeticNeutralLiteralEndpoint.finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg) (act g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g A)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g dc)(rn g du) R q1 lift ar br0 aa bb L H prod o0 eq0 r0 hf0 ha0 nl src0 (m _ Grade) raw frm0 price sc0 up branches).
 eapply step;[exact o0|exact eq0|exact r0|exact hf0|exact ha0|exact nl|exact src0|exact (m _ Grade)|exact raw|exact frm0|exact price|exact sc0|exact up|exact branches].
Qed.
Definition at_origin (step:child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))(NL:derives G (Not(lambda F)))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))(Grade:derives G (Eq cb (p 13))):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticParallelPassModels.all_tables G (it 48 v));intros J g pp m costs ready0;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename;rewrite ArithmeticTermTowerBounds.iterate_rename in ready0.
 pose proof (ArithmeticSourceBetaLeafCases.lift G e a b c r d i k w p wa wc wt wx v q j h u z J g m O) as o0.
 eapply (at_frame step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(act g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g A)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g dc)(rn g du) pp o0);[term_eq m E|carry m P0 ArithmeticParallelPassBounds.ready_rename|carry m HF ArithmeticSelectedSourceHistories.seen_ren|carry m HA ArithmeticSelectedSourceHistories.seen_ren|nlambda m NL|source_parts m origin|exact (m _ Grade)|exact ready0].
Qed.
Theorem neutral (step:child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))(NL:derives G (Not(lambda F))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticNeutralSourceOrigin.original G e a b c r d i k w p wa wc wt wx v q j h u z f arg);[exact O|exact E|].
 intros J g A B ca av cb bv s dc du m src0 grade0;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose proof (ArithmeticSourceBetaLeafCases.lift G e a b c r d i k w p wa wc wt wx v q j h u z J g m O) as o0.
 eapply (at_origin step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(act g q0)(rn g F)(rn g V)(rn g I)(rn g K) A B ca av cb bv s dc du o0);[term_eq m E|carry m P0 ArithmeticParallelPassBounds.ready_rename|carry m HF ArithmeticSelectedSourceHistories.seen_ren|carry m HA ArithmeticSelectedSourceHistories.seen_ren|nlambda m NL|exact src0|exact grade0].
Qed.
End ArithmeticNeutralSourceApplication.
Print Assumptions ArithmeticNeutralSourceApplication.neutral.
