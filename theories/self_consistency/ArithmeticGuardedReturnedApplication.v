(** A returned original application whose new operand is neutral discharges
    its entire lower preservation obligation for an arbitrary body. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticCapturedApplicationOrigin ArithmeticCapturedIntermediate ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticCapturedBetaEndpoint ArithmeticScopedApplicationCases ArithmeticJointBetaInputs ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticNeutralSourceApplication.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedSourceApplication ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseRenaming ArithmeticClauseFormula.
From PTSrk.SelfConsistency Require Import ArithmeticGuardedCapturedArgument ArithmeticGuardedArgumentSelection ArithmeticGuardedSourceReserve ArithmeticGuardedSourceArgument ArithmeticGuardedPriceTemplate ArithmeticGuardedArgumentWorker ArithmeticCapturedDependentApplication.
Module ArithmeticGuardedReturnedApplication.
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

Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation cap:=ArithmeticCapturedApplicationOrigin.history.
Local Abbreviation store:=ArithmeticCapturedIntermediate.room.
Local Abbreviation funded:=ArithmeticGuardedArgumentSelection.funded.
Theorem application (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (Nu:derives G (nf (at_model b)(p 2) u))
 (nonlambda:derives G (Not (lambda V))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof (ArithmeticGuardedSourceReserve.beta_seed (4781+3669) ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as base.
 pose proof (ArithmeticGuardedSourceArgument.funded _ _ _ _ base) as paid.
 destruct (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [mp dest inc sx0 nx0 ps pn d0 d1].
 eapply ArithmeticCapturedDependentApplication.application;[exact children|exact O|exact E|exact P0|exact HF|exact HA|exact Nu|].
 intros J g0 earlier ret f0 a0 m origin;pose proof (m _ dest) as d2;rewrite conditions_rename,at_model_rename in d2.
 pose proof (m _ paid) as p1;rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticTermTowerBounds.iterate_rename,at_model_rename in p1.
 pose proof (m _ nonlambda) as nl1;unfold Not in nl1;cbn [rename_formula] in nl1;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nl1.
 intros K0 l Q A B ca av cb bv body ml place grade outer L g x hx y hy mg rw.
 pose proof (ml _ d2) as d3;rewrite conditions_rename in d3;pose proof (mg _ d3) as d4;rewrite conditions_rename in d4.
 pose proof (ml _ p1) as p2;rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticTermTowerBounds.iterate_rename in p2.
 pose proof (mg _ p2) as p3;rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticTermTowerBounds.iterate_rename in p3.
 pose proof (ml _ nl1) as nl2;unfold Not in nl2;cbn [rename_formula] in nl2;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nl2;pose proof (mg _ nl2) as nl3;unfold Not in nl3;cbn [rename_formula] in nl3;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nl3.
 destruct (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ mg place) as [mm fromP toP sx nx bs bn witness tables].
 eapply and_left;exact (ArithmeticGuardedCapturedArgument.at_funded _ _ _ _ _ _ _ _ _ _ mm d4 toP bs bn p3 (ArithmeticGuardedArgumentWorker.admissible _ _ _ nl3) rw).
Qed.
End ArithmeticGuardedReturnedApplication.
Print Assumptions ArithmeticGuardedReturnedApplication.application.
