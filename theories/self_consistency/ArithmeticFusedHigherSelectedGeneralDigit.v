(** The selected normal callee may have an arbitrary annotated body. Its
    rank-two source leaves one greedy sweep for the actual firing argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticSelectedSourceHistories ArithmeticNormalizedApplicationOrigin
 ArithmeticNeutralProductHistory ArithmeticNeutralProjectionBudget ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticProductResidualHistories
 ArithmeticCapturedIntermediate ArithmeticNeutralLiteralEndpoint ArithmeticApplicationResidualCases ArithmeticTypedSourceParallelContractum
 ArithmeticSourceTypedEndpoint ArithmeticCapturedRankedLiteral ArithmeticDiscreteOrder ArithmeticCapturedDependentApplication
 ArithmeticCapturedLiteralEntry ArithmeticGuardedCapturedTwoDigit ArithmeticSourceBetaCommonRoom ArithmeticFusedHigherSelectedLeaf ArithmeticHereditaryNormalSetup ArithmeticNormalConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticFusedHigherSweepTerminal ArithmeticFusedHigherSweepFunction ArithmeticFusedOuterSourcePass ArithmeticTypedLambdaBody ArithmeticTypedSourceTransfer
 ArithmeticBinaryConstructors ArithmeticEquality ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticCapturedPhysicalRank ArithmeticFactTransport ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect ArithmeticDiscreteOrder ArithmeticFusedZeroHead.
Module ArithmeticFusedHigherSelectedGeneralDigit.
Import ArithmeticEquality.ArithmeticEquality ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts. Local Abbreviation wt0:=ArithmeticNeutralProductHistory.raw.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar).
Local Abbreviation leaf b a:=(unary (ArithmeticNormalConstructors.leaf_tag b) a).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Theorem at_digit G ann body Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (unit:derives G (Eq k0 (Succ Zero)))(nfbody:derives G (nf Q (Succ(p 2))body))(head:derives G (Eq f0 (lam ann body)))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (Two:derives G (Le (p 12)(Succ(Succ Zero))))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 assert (frame0:derives G (frm (shr v q))).
 { apply ArithmeticTypedSourceParallelContractum.shared_model;destruct O as [src guard last frame0 term_t type_t];exact frame0. }
 pose (frame1:=ArithmeticTypedSourceParallelContractum.shared_model G v q0 P0).
 pose (room0:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
 pose (depth:=ArithmeticSourceBetaCommonRoom.depth _ _ _ _ _ _ room0).
 pose (size:=and_left _ _ _ (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O)).
 pose (from:=ArithmeticCapturedIntermediate.from_children _ _ _ _ _ Place).
 pose (model:=ArithmeticCapturedIntermediate.model _ _ _ _ _ Place).
 pose (hist:=and_right _ _ _ (and_right _ _ _ Cap)).
 pose (edge:=ArithmeticFusedOuterSourcePass.pass G (shr v q0)(p 2) f0 F k0 unit (and_left _ _ _ (and_right _ _ _ hist))).
 pose (literal:=ArithmeticFusedHigherSweepFunction.pinned G Q (shr v q0)(p 2)(p 3)aa bb f0 F ann body model frame1 edge head nfbody (and_right _ _ _ (and_left _ _ _ C))(and_left _ _ _ (and_left _ _ _ C))).
 pose (bounds:=ArithmeticCapturedPhysicalRank.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q f arg q0 F I A B ca av cb bv s dc du aa body O E P0 HF Place origin (and_right _ _ _ (and_left _ _ _ C))literal).
 assert (low:derives G (Le av (Succ Zero))) by (apply ArithmeticDiscreteOrder.reflects;eapply transitive;[exact (and_left _ _ _ bounds)|exact Two]).
 assert (ty0:derives G (ArithmeticTypedEnvironmentSyntax.typing Q (p 2)(p 3)(lam aa body)(pi aa bb))) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ C))];repeat first [split|apply eq_reflexivity|exact literal|exact tt]).
 pose (inner:=ArithmeticTypedLambdaBody.body G (normal_bound Q)(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(p 2)(p 3)aa body aa bb (normal_model _ _ model)(and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ C))))ty0).
 assert (typed_arg:derives G (ArithmeticSourceBinderOffsets.input Q (p 2)(p 3)V aa ca av)).
 { apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ C))|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ C)))|]].
   eapply (ArithmeticTypedSourceTransfer.numeric G (at_model w) Q Natural [ca;av] from);get origin. }
 assert (work:derives G (ArithmeticFusedOuterSourceSelect.work true Q (p 2)(p 3)aa body bb cb)) by (apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ C))))|apply and_intro;[exact nfbody|exact (and_right _ _ _ inner)]]).
 assert (nu:derives G (nf Q (p 2) u)).
 { eapply (ArithmeticFusedHigherSweepTerminal.captured G Q (shr v q)(shr v q0)(shr v q0)(p 2)(p 3)aa body bb V ca av cb k0 z0 f0 a0 u F (p 12)ann);
   [exact model|exact typed_arg|exact low|exact work|exact frame0|exact frame1|exact T|exact head|exact unit|exact Cap|].
   intros J g N move mn result;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
   pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ move Place) as pl;destruct pl as [mq fromC toC sx nx bs bn wi st].
   pose proof (move _ depth) as dp;pose proof (move _ size) as sz;cbn [rename_formula] in sz;rewrite ArithmeticTermTowerBounds.iterate_rename in sz.
   eapply ArithmeticCapturedIntermediate.normal;[exact mn|exact mq|exact sx|exact nx| |exact sz|exact result].
   eapply transitive;[exact dp|apply ArithmeticTermTowerBounds.increasing]. }
 exact (ArithmeticGuardedCapturedTwoDigit.at_digit G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0 O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C nu S T U Cap Two grade).
Qed.
End ArithmeticFusedHigherSelectedGeneralDigit.
Print Assumptions ArithmeticFusedHigherSelectedGeneralDigit.at_digit.
