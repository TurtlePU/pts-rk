(** The visible annotation of the firing lambda determines the original
    hidden domain grade, at any positive remaining number of sweeps. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticSelectedSourceHistories ArithmeticNormalizedApplicationOrigin
 ArithmeticNeutralProductHistory ArithmeticNeutralProjectionBudget ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticProductResidualHistories
 ArithmeticCapturedIntermediate ArithmeticNeutralLiteralEndpoint ArithmeticApplicationResidualCases ArithmeticTypedSourceParallelContractum
 ArithmeticSourceTypedEndpoint ArithmeticCapturedRankedLiteral ArithmeticDiscreteOrder ArithmeticCapturedDependentApplication
 ArithmeticCapturedLiteralEntry ArithmeticGuardedCapturedTwoDigit ArithmeticSourceBetaCommonRoom ArithmeticHereditaryNormalSetup.
From PTSrk.SelfConsistency Require Import ArithmeticFusedHigherJointSource ArithmeticFusedHigherJointFunction ArithmeticFusedHigherVisibleDomain ArithmeticParallelNormalEndpoint ArithmeticFusedHigherJointNormal ArithmeticGuardedJointCursor ArithmeticGuardedCapturedNeutralNormal ArithmeticTypedLambdaBody ArithmeticTypedSourceTransfer
 ArithmeticBinaryConstructors ArithmeticEquality ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticCapturedPhysicalRank ArithmeticFactTransport ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect ArithmeticDiscreteOrder ArithmeticFusedZeroHead.
Module ArithmeticFusedHigherJointVisible.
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
Local Abbreviation srt:=(unary TSort). Local Abbreviation clock:=ArithmeticGuardedJointCursor.cursor.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Theorem at_digit G a1 a2 body l Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (pos:derives G (Eq k0 (Succ l)))(normal:derives G (nf Q (p 2)f0))(head:derives G (Eq f0 (lam (pi (srt a1)(srt a2)) body)))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (cursor:derives G (clock (e 3)(e 4)(e 5)(e 6)(p 2)k0 f0 a0))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose (ann:=pi (srt a1)(srt a2)).
 pose (m:=ArithmeticCapturedIntermediate.model _ _ _ _ _ Place).
 pose (p0:=ArithmeticTypedSourceParallelContractum.shared_model G v q0 P0).
 pose (path:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ Cap)))).
 pose (end0:=ArithmeticParallelNormalEndpoint.from_normal G Q (shr v q0)(p 2)f0 F k0 m p0 normal path).
 assert (nf1:derives G (nf Q (p 2)(lam ann body))) by (eapply ArithmeticFactTransport.transport;[|exact normal];repeat first [split|apply eq_reflexivity|exact head|exact tt]).
 pose (kids:=ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.LamNode (p 2)ann body m nf1).
 pose (literal:=ArithmeticFusedHigherJointFunction.pinned G Q (shr v q0)(p 2)(p 3)aa bb f0 F ann body k0 m p0 path head (and_right _ _ _ kids)
   (and_right _ _ _ (and_left _ _ _ C))(and_left _ _ _ (and_left _ _ _ C))).
 pose (domain:=ArithmeticBinaryConstructors.binary_first G TLam aa body ann body (transitivity _ _ _ _ (symmetry _ _ _ literal)(transitivity _ _ _ _ end0 head))).
 assert (sort_ann:derives G (ArithmeticTypedEnvironmentSyntax.typing Q (p 2)(p 3) ann (srt ca))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ C))))];repeat first [split|apply eq_reflexivity|exact domain|exact tt]. }
 assert (num:derives G (fact (syntax_table Q)(Succ(syntax_bound Q)) Natural [ca;av])).
 { eapply (ArithmeticTypedSourceTransfer.numeric G (at_model w)Q Natural [ca;av] (ArithmeticCapturedIntermediate.from_children _ _ _ _ _ Place));get origin. }
 pose (unit:=ArithmeticFusedHigherVisibleDomain.product G Q (p 2)(p 3)a1 a2 ca av m (and_left _ _ _ kids)sort_ann num).
 exact (ArithmeticFusedHigherJointSource.at_digit G ann body l Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C pos (and_right _ _ _ kids)head S T U Cap cursor (left_equality _ _ _ _ (symmetry _ _ _ unit)(reflexive _ _))grade).
Qed.
End ArithmeticFusedHigherJointVisible.
Print Assumptions ArithmeticFusedHigherJointVisible.at_digit.
