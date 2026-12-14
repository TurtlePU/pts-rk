(** Rank-one application at a selected source occurrence. The five child
    results are local induction hypotheses, with no global child provider. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticNeutralScopeInputs ArithmeticNeutralDependentSquare ArithmeticNeutralRawResult ArithmeticNeutralCompletedSquare ArithmeticNeutralLiteralProduct
 ArithmeticNeutralReadbackChildren ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralProductHistory ArithmeticNeutralCommonSubstitutions ArithmeticNeutralApplicationTyping ArithmeticNeutralClassifierReadback
 ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticNormalizedApplicationOrigin ArithmeticSelectedSourceHistories ArithmeticTypedSourceImages
 ArithmeticProjectedSourceReserve ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticProductResidualHistories
 ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticSourceSubstitutionReadbackPrice ArithmeticFormulaActions.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedLowerEntry ArithmeticCapturedIntermediate ArithmeticCapturedBetaEndpoint ArithmeticScopedApplicationCases ArithmeticApplicationResidualCases ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticSourceStageSelection ArithmeticNormalizedProgram ArithmeticParallelPassViewSyntax ArithmeticNeutralLiteralEndpoint.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedPhysicalRank ArithmeticCapturedLiteralEntry ArithmeticTypedProductGrades.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedRankedLiteral ArithmeticCapturedDependentApplication ArithmeticGuardedCapturedArgument ArithmeticDiscreteOrder.
From PTSrk.SelfConsistency Require Import ArithmeticGradedSourceRemainder ArithmeticGreedyReturningApplication ArithmeticFusedZeroHead ArithmeticRankOneTerminal ArithmeticAtomicContractumObserver ArithmeticWorkerBodyAtomicSyntax ArithmeticDomainSyntax ArithmeticCapturedApplicationOrigin ArithmeticCapturedSourceApplication ArithmeticSourcePremiseInduction ArithmeticRankOneApplicationCases.
From PTSrk.SelfConsistency Require Import ArithmeticGuardedSourceArgument ArithmeticInductionSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedRankOneDigit.
Module ArithmeticRankOneLocalApplication.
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

Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation hist:=ArithmeticCapturedApplicationOrigin.history.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Inductive head_case G v q q0 n r u F V:Type:=
 | ordinary:derives G (Not(lambda F))->head_case G v q q0 n r u F V
 | captured:forall k z f a,hist G v q q0 n r u F V k z f a->head_case G v q q0 n r u F V.
Theorem cases G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (One:derives G (Eq (p 12)(Succ Zero)))
 (go:forall J g,move G J g->head_case J (rn g v)(ren g q)(ren g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V)->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticRankOneApplicationCases.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K _ O E P0 HF HA One).
 - apply imp_intro;pose (g:=fun i:nat=>i).
   match goal with |-derives ?J _=>assert (m:move G J g) by (intros formula proof;unfold g;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact proof) end.
   rewrite <-(ArithmeticInductionSyntax.rename_identity X);eapply (go _ g m).
   apply ordinary;unfold g;rewrite ArithmeticClauseRenaming.term_identity;apply here.
 - intros J g k0 z0 f0 a0 m sf sa sz initial;rewrite ArithmeticCapturedApplicationOrigin.reconvert in initial.
   eapply (go J g m),(captured _ _ _ _ _ _ _ _ _ k0 z0 f0 a0);constructor;assumption.
Qed.

Theorem application G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))
 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (One:derives G (Eq (p 12)(Succ Zero)))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K _ O E P0 HF HA One).
 intros J g m how;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (m _ P0) as ready0;rewrite ArithmeticParallelPassBounds.ready_rename in ready0.
 pose proof (m _ HF) as hf;rewrite ArithmeticSelectedSourceHistories.seen_ren in hf.
 pose proof (m _ HA) as ha;rewrite ArithmeticSelectedSourceHistories.seen_ren in ha.
 pose proof (m _ origin) as src;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof (m _ Raw) as rw;rewrite model_rename in rw;cbn [rename_term] in rw;rewrite ArithmeticNeutralProductHistory.raw_ren in rw.
 pose proof (m _ Frm) as fr;rewrite ArithmeticParallelPassObservation.frame_rename in fr.
 pose proof (m _ Price) as price;rewrite ArithmeticNeutralProjectionBudget.window_ren in price.
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m Sc) as scope;cbn [rename_term] in scope.
 pose proof (m _ UP) as up;cbn [rename_formula] in up;rewrite ArithmeticTermTowerBounds.iterate_rename in up.
 pose proof (m _ Branches) as branch;rewrite ArithmeticProductResidualHistories.branches_ren,ArithmeticNeutralProductHistory.raw_ren in branch.
 pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ m Place) as place;rewrite !at_model_rename in place.
 pose proof (m _ C) as kids;rewrite ArithmeticCapturedDependentApplication.smaller_ren in kids.
 destruct how as [nl|k0 z0 f0 a0 captured0].
 - eapply (ArithmeticNeutralLiteralEndpoint.finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g A)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g dc)(rn g du)(rn g R)(ren g q1)(rn g lift)(rn g ar)(rn g br0)(rn g aa)(rn g bb)(rn g L)(rn g H)(rn g prod) o1 eq ready0 hf ha nl src (m _ grade) rw fr price scope up branch).
   exact (ArithmeticCapturedDependentApplication.smaller_up _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ place) kids).
 - destruct captured0 as [sf sa sz contracted].
   eapply (ArithmeticCapturedRankOneDigit.from_children _ (rename_parameters g Q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g A)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g dc)(rn g du)(rn g R)(ren g q1)(rn g lift)(rn g ar)(rn g br0)(rn g aa)(rn g bb)(rn g L)(rn g H)(rn g prod) k0 z0 f0 a0 o1 eq ready0 hf ha src rw fr price scope up branch place kids sf sa sz contracted);
     [eapply left_equality;[apply symmetry;exact (m _ One)|apply reflexive]|exact (m _ grade)].
Qed.
Theorem at_most_one G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))
 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (One:derives G (Le (p 12)(Succ Zero)))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply or_elim;[exact (forward _ _ _ (arithmetic _ _ (order_successor _ _)) One)| |].
 all:pose (g:=fun i:nat=>i).
 all:match goal with |-derives ?J _=>assert (m:move G J g) by (intros formula proof;unfold g;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact proof) end.
 all:pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 all:rewrite <-(ArithmeticInductionSyntax.rename_identity (endpt (at_model b)(p 2)(p 3) u z (p 13))),ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 - eapply (ArithmeticGuardedSourceArgument.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
   apply imp_intro;unfold ArithmeticSourcePremiseInduction.acted,g;rewrite !ArithmeticClauseRenaming.term_identity;apply under,here.
 -
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (m _ P0) as ready0;rewrite ArithmeticParallelPassBounds.ready_rename in ready0.
 pose proof (m _ HF) as hf;rewrite ArithmeticSelectedSourceHistories.seen_ren in hf.
 pose proof (m _ HA) as ha;rewrite ArithmeticSelectedSourceHistories.seen_ren in ha.
 pose proof (m _ origin) as src;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof (m _ Raw) as rw;rewrite model_rename in rw;cbn [rename_term] in rw;rewrite ArithmeticNeutralProductHistory.raw_ren in rw.
 pose proof (m _ Frm) as fr;rewrite ArithmeticParallelPassObservation.frame_rename in fr.
 pose proof (m _ Price) as price;rewrite ArithmeticNeutralProjectionBudget.window_ren in price.
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m Sc) as scope;cbn [rename_term] in scope.
 pose proof (m _ UP) as up;cbn [rename_formula] in up;rewrite ArithmeticTermTowerBounds.iterate_rename in up.
 pose proof (m _ Branches) as branch;rewrite ArithmeticProductResidualHistories.branches_ren,ArithmeticNeutralProductHistory.raw_ren in branch.
 pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ m Place) as place;rewrite !at_model_rename in place.
 pose proof (m _ C) as kids;rewrite ArithmeticCapturedDependentApplication.smaller_ren in kids.
 eapply (application _ (rename_parameters g Q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g A)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g dc)(rn g du)(rn g R)(ren g q1)(rn g lift)(rn g ar)(rn g br0)(rn g aa)(rn g bb)(rn g L)(rn g H)(rn g prod) o1 eq ready0 hf ha src rw fr price scope up branch place kids);
 [unfold ArithmeticSourcePremiseInduction.acted,g;rewrite !ArithmeticClauseRenaming.term_identity;apply here|exact (m _ grade)].
Qed.
End ArithmeticRankOneLocalApplication.
Print Assumptions ArithmeticRankOneLocalApplication.cases.
Print Assumptions ArithmeticRankOneLocalApplication.application.
Print Assumptions ArithmeticRankOneLocalApplication.at_most_one.
