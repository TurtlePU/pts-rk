(** At a genuine contracted application digit of outer operand grade at
    most two, the original grade computation puts the generated operand
    at grade at most one. Its ordinary captured histories then supply the
    full fixed-destination typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticSelectedSourceHistories ArithmeticNormalizedApplicationOrigin
 ArithmeticNeutralProductHistory ArithmeticNeutralProjectionBudget ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticProductResidualHistories
 ArithmeticCapturedIntermediate ArithmeticNeutralLiteralEndpoint ArithmeticApplicationResidualCases ArithmeticTypedSourceParallelContractum
 ArithmeticSourceTypedEndpoint ArithmeticCapturedRankedLiteral ArithmeticDiscreteOrder ArithmeticCapturedDependentApplication
 ArithmeticCapturedLiteralEntry ArithmeticGuardedCapturedTwo.
Module ArithmeticGuardedCapturedTwoDigit.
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
Definition with_bound G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))(Nu:derives G (nf Q (p 2) u))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (bound:derives G (Or (Le av (Succ Zero))(Le (p 12)(Succ(Succ Zero)))))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedRankedLiteral.at_digit _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0 _ O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C Nu S T U Cap).
 intros J g body m eq ranked rows;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 assert (av0:derives J (Le (rn g av) (Succ Zero))).
 { eapply or_elim;[exact (m _ bound)|apply here|apply ArithmeticDiscreteOrder.reflects].
   eapply transitive;[apply under;eapply and_left;exact ranked|apply here]. }
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as oj.
 pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ m Place) as rj;rewrite !at_model_rename in rj.
 eapply ArithmeticCapturedDependentApplication.open_rows;[exact rows|];intros K0 l x dx y dy ml rw;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ml oj) as ok0.
 pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ ml rj) as rk;rewrite !at_model_rename in rk.
 pose (slots0:=act l (act g (slots (p 2)(p 3) V aa bb u z ca av cb bv))).
 pose proof (ArithmeticGuardedCapturedTwo.returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok0 _ slots0 _ _ _ _ _ rk rw (ml _ av0)) as done.
 rewrite !at_model_rename.
 pose proof (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ rk) as incl.
 eapply (ArithmeticCapturedDependentApplication.reenter K0 _ _ slots0 (rn l body) x dx y dy _ incl);[exact (ml _ (m _ grade))|exact rw|exact (and_left _ _ _ done)].
Qed.
Theorem at_digit G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))(Nu:derives G (nf Q (p 2) u))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (Two:derives G (Le (p 12)(Succ(Succ Zero))))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 exact (with_bound G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C Nu S T U Cap (or_right _ _ _ Two) grade).
Qed.
End ArithmeticGuardedCapturedTwoDigit.
Print Assumptions ArithmeticGuardedCapturedTwoDigit.at_digit.
