(** Select the original hidden product and its two strictly earlier child
    typings before imposing any normality condition on the parent. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticCapturedSourceApplication.
Module ArithmeticGuardedSourceChildTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Ltac reduce_moves H:=unfold ArithmeticSourcePremiseInduction.acted,ArithmeticParallelPassObservation.ren in H;
 repeat first [rewrite ArithmeticCapturedApplicationOrigin.moved_comp in H|rewrite ArithmeticEquality.rename_term_comp in H].
Definition select_full (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (go:forall J g Q R q1 xl ar br0 aa bb L H prod A B ca av cb bv t dc du,ext G J g->ArithmeticCapturedIntermediate.room J (at_model(moved g w))Q(at_model(moved g b))(rn g v)->
 ArithmeticCapturedApplicationOrigin.selected w (p 2)(p 3)(wa 7)(wc 7)f arg(wx 7)(p 12)(p 13)v J g R q1 xl ar br0 aa bb L H prod A B ca av cb bv t dc du->
 derives J (ArithmeticNeutralLiteralEndpoint.smaller Q (rn g(p 2))(rn g(p 3))(rn g F)(rn g V)aa bb(rn g z)ca cb)->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticCapturedApplicationOrigin.original G e a b c r d i k w p wa wc wt wx v q j h u z f arg X O E).
 intros J g R q1 xl ar br0 aa bb L H prod A B ca av cb bv t dc du m selected.
 destruct selected as [[[[[[[src grade] rw] fr] price] scope] up] branches].
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 eapply (ArithmeticCapturedIntermediate.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
 intros K0 l Q ml room;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (gl:=fun i=>l(g i));pose (mg:=join _ _ _ _ _ m ml).
 rewrite !at_model_rename in room.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg O) as o2.
 rewrite !ArithmeticCapturedApplicationOrigin.moved_comp in room;rewrite ArithmeticEquality.rename_term_comp in room.
 pose proof (mg _ E) as eq2;cbn [rename_formula] in eq2;rewrite ArithmeticBinaryConstructors.binary_rename in eq2.
 pose proof (mg _ P0) as p2;rewrite ArithmeticParallelPassBounds.ready_rename in p2.
 pose proof (mg _ HF) as hf;rewrite ArithmeticSelectedSourceHistories.seen_ren in hf;pose proof (mg _ HA) as ha;rewrite ArithmeticSelectedSourceHistories.seen_ren in ha.
 pose proof (ml _ src) as src2;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in src2;cbn [rename_term] in src2;reduce_moves src2.
 pose proof (ml _ grade) as grade2;cbn [rename_formula] in grade2;reduce_moves grade2.
 pose proof (ml _ rw) as rw2;rewrite model_rename in rw2;cbn [rename_term] in rw2;rewrite ArithmeticNeutralProductHistory.raw_ren in rw2;reduce_moves rw2.
 pose proof (ml _ fr) as fr2;rewrite ArithmeticParallelPassObservation.frame_rename in fr2.
 pose proof (ml _ price) as price2;rewrite ArithmeticNeutralProjectionBudget.window_ren in price2;reduce_moves price2.
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml scope) as sc2;cbn [rename_term] in sc2;reduce_moves sc2.
 pose proof (ml _ up) as bound2;cbn [rename_formula] in bound2;rewrite ArithmeticTermTowerBounds.iterate_rename in bound2;reduce_moves bound2.
 pose proof (ml _ branches) as tr2;rewrite ArithmeticProductResidualHistories.branches_ren,ArithmeticNeutralProductHistory.raw_ren in tr2;reduce_moves tr2.
 pose proof (children _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(act gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(act l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod) o2 eq2 p2 hf ha room src2 grade2 rw2 fr2 price2 sc2 bound2 tr2) as kids.
 exact (go K0 gl Q (rn l R)(act l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod)
 (rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du) mg room (((((((src2,grade2),rw2),fr2),price2),sc2),bound2),tr2) kids).
Qed.
Theorem select (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (go:forall J g Q aa bb ca cb,ext G J g->ArithmeticCapturedIntermediate.room J (at_model(moved g w))Q(at_model(moved g b))(rn g v)->
 derives J (ArithmeticNeutralLiteralEndpoint.smaller Q (rn g(p 2))(rn g(p 3))(rn g F)(rn g V)aa bb(rn g z)ca cb)->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (select_full children G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X O E P0 HF HA).
 intros J g Q R q1 xl ar br0 aa bb L H prod A B ca av cb bv t dc du m pl _ kids;exact (go J g Q aa bb ca cb m pl kids).
Qed.
End ArithmeticGuardedSourceChildTyping.
Print Assumptions ArithmeticGuardedSourceChildTyping.select.
