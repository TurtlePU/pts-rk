(** At an arbitrarily long positive capture, a normal firing-time lambda
    body and literal domain grade at most one suffice for the original
    subject typing, normality, classifier typing and classifier normality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticSelectedSourceHistories ArithmeticNormalizedApplicationOrigin
 ArithmeticNeutralProductHistory ArithmeticNeutralProjectionBudget ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticProductResidualHistories
 ArithmeticCapturedIntermediate ArithmeticNeutralLiteralEndpoint ArithmeticApplicationResidualCases ArithmeticTypedSourceParallelContractum
 ArithmeticSourceTypedEndpoint ArithmeticCapturedRankedLiteral ArithmeticDiscreteOrder ArithmeticCapturedDependentApplication
 ArithmeticCapturedLiteralEntry ArithmeticGuardedCapturedTwoDigit ArithmeticSourceBetaCommonRoom ArithmeticHereditaryNormalSetup.
From PTSrk.SelfConsistency Require Import ArithmeticFusedHigherJointFunction ArithmeticFusedHigherJointNormal ArithmeticGuardedJointCursor ArithmeticGuardedCapturedNeutralNormal ArithmeticTypedLambdaBody ArithmeticTypedSourceTransfer
 ArithmeticBinaryConstructors ArithmeticEquality ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticCapturedPhysicalRank ArithmeticFactTransport ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect ArithmeticDiscreteOrder ArithmeticFusedZeroHead.
Module ArithmeticFusedHigherJointSource.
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
Local Abbreviation clock:=ArithmeticGuardedJointCursor.cursor.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Theorem at_digit G ann body l Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (pos:derives G (Eq k0 (Succ l)))(nfbody:derives G (nf Q (Succ(p 2))body))(head:derives G (Eq f0 (lam ann body)))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (cursor:derives G (clock (e 3)(e 4)(e 5)(e 6)(p 2)k0 f0 a0))(low:derives G (Le av (Succ Zero)))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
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
 pose (literal:=ArithmeticFusedHigherJointFunction.pinned G Q (shr v q0)(p 2)(p 3)aa bb f0 F ann body k0 model frame1
 (and_left _ _ _ (and_right _ _ _ hist)) head nfbody (and_right _ _ _ (and_left _ _ _ C))(and_left _ _ _ (and_left _ _ _ C))).
 assert (ty0:derives G (ArithmeticTypedEnvironmentSyntax.typing Q (p 2)(p 3)(lam aa body)(pi aa bb))) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ C))];repeat first [split|apply eq_reflexivity|exact literal|exact tt]).
 pose (inner:=ArithmeticTypedLambdaBody.body G (normal_bound Q)(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(p 2)(p 3)aa body aa bb (normal_model _ _ model)(and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ C))))ty0).
 assert (typed_arg:derives G (ArithmeticSourceBinderOffsets.input Q (p 2)(p 3)V aa ca av)).
 { apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ C))|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ C)))|]].
   eapply (ArithmeticTypedSourceTransfer.numeric G (at_model w) Q Natural [ca;av] from);get origin. }
 assert (work:derives G (ArithmeticFusedOuterSourceSelect.work true Q (p 2)(p 3)aa body bb cb)) by (apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ C))))|apply and_intro;[exact nfbody|exact (and_right _ _ _ inner)]]).
 assert (res:derives G (ArithmeticGuardedCapturedNeutralNormal.room Q v (p 2)u)).
 { destruct Place as [mq from0 to0 sx nx bs bn wi st];apply and_intro;[exact sx|apply and_intro;[exact nx|apply and_intro;[eapply transitive;[exact depth|apply ArithmeticTermTowerBounds.increasing]|exact size]]]. }
 assert (run:derives G (ArithmeticFusedHigherJointNormal.seen (shr v q)(shr v q0)(shr v q0)e (p 2)(p 12)u F V k0 z0 f0 a0 ann body l)).
 { repeat first [exact frame0|exact frame1|exact cursor|exact pos|exact head|exact Cap|apply and_intro]. }
 pose (nu:=ArithmeticFusedHigherJointNormal.normal G Q (shr v q)(shr v q0)(shr v q0)e v (p 2)(p 3)aa bb (p 12)u F V k0 z0 f0 a0 ann body l ca av cb model res run S T typed_arg low work).
 exact (ArithmeticGuardedCapturedTwoDigit.with_bound G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0 O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C nu S T U Cap (or_left _ _ _ low) grade).
Qed.
End ArithmeticFusedHigherJointSource.
Print Assumptions ArithmeticFusedHigherJointSource.at_digit.
