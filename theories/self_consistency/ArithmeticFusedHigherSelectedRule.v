(** At grade two a selected-variable operator fires its normal functional
    replacement on the first sweep. The last sweep then returns a normal
    subject at the fixed destination for every annotated replacement body. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticFusedHigherSelectedSource ArithmeticFusedHigherSelectedDigit ArithmeticFusedHigherSelectedLeaf ArithmeticNormalConstructors ArithmeticTypedShiftLambda ArithmeticTypedEnvironment.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticFusedHigherSelectedGeneralDigit ArithmeticSourceBinderOffsets ArithmeticTypedSourceTransfer.
Module ArithmeticFusedHigherSelectedRule.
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
Local Abbreviation leaf v name:=(unary (ArithmeticNormalConstructors.leaf_tag v)name).
Local Abbreviation var:=(unary TVar).
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one).
Lemma rigid_ren v name g:rename_formula g (ArithmeticFusedHigherSelectedLeaf.rigid v name)=ArithmeticFusedHigherSelectedLeaf.rigid v (rn g name).
Proof. destruct v;reflexivity. Qed.
Local Ltac reduce_moves H:=unfold ArithmeticSourcePremiseInduction.acted,ArithmeticParallelPassObservation.ren in H;
 repeat first [rewrite ArithmeticCapturedApplicationOrigin.moved_comp in H|rewrite ArithmeticEquality.rename_term_comp in H].
Inductive certificate G f V U:Type:=
| leaf_call leaf_kind outer name A0 b0:derives G (ArithmeticFusedHigherSelectedLeaf.rigid leaf_kind name)->
 derives G (Eq f (lam outer (app (var Zero)(leaf leaf_kind name))))->derives G (Eq V(lam A0 b0))->certificate G f V U
| normal_call ann t:derives G (Eq f U)->derives G (Eq f (lam ann t))->certificate G f V U.
Definition cases (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (H0:ArithmeticCapturedApplicationOrigin.history G v q q0 (p 2)(p 12) u F V k0 z0 f0 a0)
 (Two:derives G (Eq (p 12)two))(unit:derives G (Eq k0 one))(cert:certificate G f0 V (wx 7)):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedApplicationOrigin.original G e a b c r d i k w p wa wc wt wx v q j h u z f arg _ O E).
 intros J g R q1 xl ar br0 aa bb L H prod A B ca av cb bv t dc du m selected.
 destruct selected as [[[[[[[src grade] rw] fr] price] scope] up] branches].
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 eapply (ArithmeticCapturedIntermediate.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
 intros K0 l Q ml room;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (gl:=fun i=>l(g i));pose (mg:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m ml).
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
 pose proof (children _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(ArithmeticParallelPassObservation.ren gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(ArithmeticParallelPassObservation.ren l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod) o2 eq2 p2 hf ha room src2 grade2 rw2 fr2 price2 sc2 bound2 tr2) as kids.
 pose proof (ArithmeticCapturedApplicationOrigin.history_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg H0) as hh;destruct hh as [sf sa sz contracted].
 rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 assert (low:derives K0 (Le (rn gl(p 12)) two)) by (eapply left_equality;[apply symmetry;exact (mg _ Two)|apply reflexive]).
 destruct cert as [leaf_kind outer name A0 b0 rigid old head|ann t0 same head].
 - pose proof (mg _ old) as old2;cbn [rename_formula] in old2;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in old2.
   pose proof (mg _ head) as hd;cbn [rename_formula] in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd.
   pose proof (mg _ rigid) as rd;rewrite rigid_ren in rd.
   exact (ArithmeticFusedHigherSelectedDigit.at_digit _ leaf_kind (rn gl outer)(rn gl name)(rn gl A0)(rn gl b0) Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(ArithmeticParallelPassObservation.ren gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(ArithmeticParallelPassObservation.ren l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod)(rn gl k0)(rn gl z0)(rn gl f0)(rn gl a0)
     o2 eq2 p2 hf ha src2 rw2 fr2 price2 sc2 bound2 tr2 room kids (mg _ unit) rd old2 hd sf sa sz contracted low grade2).
 - pose proof (mg _ head) as hd;cbn [rename_formula] in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd.
   pose (given:=ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o2).
   pose (from:=ArithmeticCapturedIntermediate.from_children _ _ _ _ _ room).
   pose (normal:=ArithmeticTypedSourceTransfer.auxiliary K0 _ Q ArithmeticNormalizedProgram.Normal [rn gl (p 2);rn gl (wx 7)] from (and_right _ _ _ (and_left _ _ _ given))).
   assert (fnorm:derives K0 (nf Q (rn gl (p 2))(rn gl f0))) by (eapply ArithmeticFactTransport.transport;[|exact normal];split;[apply eq_reflexivity|split;[apply symmetry;exact (mg _ same)|exact tt]]).
   assert (nlam:derives K0 (nf Q (rn gl(p 2))(lam (rn gl ann)(rn gl t0)))) by (eapply ArithmeticFactTransport.transport;[|exact fnorm];repeat first [split|apply eq_reflexivity|exact hd|exact tt]).
   pose (nbody:=and_right _ _ _ (ArithmeticFusedZeroHead.children K0 Q ArithmeticBinaryConstructors.LamNode (rn gl(p 2))(rn gl ann)(rn gl t0)(ArithmeticCapturedIntermediate.model _ _ _ _ _ room)nlam)).
   exact (ArithmeticFusedHigherSelectedGeneralDigit.at_digit _ (rn gl ann)(rn gl t0) Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(ArithmeticParallelPassObservation.ren gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(ArithmeticParallelPassObservation.ren l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod)(rn gl k0)(rn gl z0)(rn gl f0)(rn gl a0)
     o2 eq2 p2 hf ha src2 rw2 fr2 price2 sc2 bound2 tr2 room kids (mg _ unit) nbody hd sf sa sz contracted low grade2).
Qed.

Definition returned (children:ArithmeticCapturedSourceApplication.child_cases) G leaf_kind outer name A0 b0 e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (H0:ArithmeticCapturedApplicationOrigin.history G v q q0 (p 2)(p 12) u F V k0 z0 f0 a0)
 (Two:derives G (Eq (p 12)two))(unit:derives G (Eq k0 one))(rigid:derives G (ArithmeticFusedHigherSelectedLeaf.rigid leaf_kind name))
 (old:derives G (Eq f0 (lam outer (app (var Zero)(leaf leaf_kind name)))))(head:derives G (Eq V(lam A0 b0))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof. eapply (cases children);[exact O|exact E|exact P0|exact HF|exact HA|exact H0|exact Two|exact unit|exact (leaf_call G f0 V (wx 7) leaf_kind outer name A0 b0 rigid old head)]. Qed.

Theorem general (children:ArithmeticCapturedSourceApplication.child_cases) G ann t e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (grade:derives G (Eq (p 12)two))(selected:derives G (Eq f (var Zero)))
 (source:derives G (Eq (wx 7)(lam ann t))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 assert (fn:derives G (lambda (wx 7))) by (eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact source|apply ArithmeticTypedEnvironment.lambda_intro]).
 eapply (ArithmeticFusedHigherSelectedSource.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K one _ O E P0 HF HA grade selected fn).
 intros J g z0 f0 a0 m sf sa sz pinned initial;rewrite ArithmeticCapturedApplicationOrigin.reconvert in initial.
 assert (hh:ArithmeticCapturedApplicationOrigin.history J (rn g v)(ArithmeticParallelPassObservation.ren g q)(ArithmeticParallelPassObservation.ren g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V) one z0 f0 a0) by (constructor;assumption).
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 pose proof (m _ source) as src;cbn [rename_formula] in src;rewrite ArithmeticBinaryConstructors.binary_rename in src.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (m _ P0) as p0;rewrite ArithmeticParallelPassBounds.ready_rename in p0.
 pose proof (m _ HF) as h1;rewrite ArithmeticSelectedSourceHistories.seen_ren in h1;pose proof (m _ HA) as h2;rewrite ArithmeticSelectedSourceHistories.seen_ren in h2.
 rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 eapply (cases children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ArithmeticParallelPassObservation.ren g q0)(rn g F)(rn g V)(rn g I)(rn g K) one z0 f0 a0 o1 eq p0 h1 h2 hh (m _ grade) (eq_reflexivity _ _));eapply (normal_call _ _ _ _ (rn g ann)(rn g t));[exact pinned|eapply transitivity;[exact pinned|exact src]].
Qed.

Theorem functional (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (grade:derives G (Eq (p 12)two))(selected:derives G (Eq f (var Zero)))(fn:derives G (lambda (wx 7))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact fn];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 match goal with |-derives (?W::?J) _=>pose (g:=fun i=>2+i);pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 2 (wx 7) G W);pose (shape:=here J W) end.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (m _ P0) as mp;rewrite ArithmeticParallelPassBounds.ready_rename in mp.
 pose proof (m _ HF) as a1;rewrite ArithmeticSelectedSourceHistories.seen_ren in a1;pose proof (m _ HA) as a2;rewrite ArithmeticSelectedSourceHistories.seen_ren in a2.
 pose proof (m _ selected) as sel;cbn [rename_formula] in sel;rewrite ArithmeticArgumentPruning.unary_rename in sel.
 exact (general children _ (Var 1)(Var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1 eq mp a1 a2 (m _ grade) sel shape).
Qed.

Theorem application (children:ArithmeticCapturedSourceApplication.child_cases) G leaf_kind outer name A0 b0 e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (grade:derives G (Eq (p 12)two))(selected:derives G (Eq f (var Zero)))(rigid:derives G (ArithmeticFusedHigherSelectedLeaf.rigid leaf_kind name))
 (source:derives G (Eq (wx 7)(lam outer (app (var Zero)(leaf leaf_kind name)))))(functional:derives G (Eq V(lam A0 b0))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof. exact (general children G outer (app (var Zero)(leaf leaf_kind name)) e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K O E P0 HF HA grade selected source). Qed.
End ArithmeticFusedHigherSelectedRule.
Print Assumptions ArithmeticFusedHigherSelectedRule.functional.
Print Assumptions ArithmeticFusedHigherSelectedRule.application.
