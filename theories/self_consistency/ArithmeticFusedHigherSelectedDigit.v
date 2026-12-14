(** Recover the original, fixed-destination beta-source typing when the
    captured lambda calls the selected variable on a rigid leaf and one
    original sweep remains. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticSelectedSourceHistories ArithmeticNormalizedApplicationOrigin
 ArithmeticNeutralProductHistory ArithmeticNeutralProjectionBudget ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticProductResidualHistories
 ArithmeticCapturedIntermediate ArithmeticNeutralLiteralEndpoint ArithmeticApplicationResidualCases ArithmeticTypedSourceParallelContractum
 ArithmeticSourceTypedEndpoint ArithmeticCapturedRankedLiteral ArithmeticDiscreteOrder ArithmeticCapturedDependentApplication
 ArithmeticCapturedLiteralEntry ArithmeticGuardedCapturedTwoDigit ArithmeticSourceBetaCommonRoom ArithmeticFusedHigherSelectedLeaf ArithmeticHereditaryNormalSetup ArithmeticNormalConstructors.
Module ArithmeticFusedHigherSelectedDigit.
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
Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar).
Local Abbreviation leaf b a:=(unary (ArithmeticNormalConstructors.leaf_tag b) a).
Theorem at_digit G leaf_kind outer name A0 b0 Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (unit:derives G (Eq k0 (Succ Zero)))(rd:derives G (ArithmeticFusedHigherSelectedLeaf.rigid leaf_kind name))
 (old:derives G (Eq f0 (lam outer (app (var Zero)(leaf leaf_kind name)))))(head:derives G (Eq V (lam A0 b0)))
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
 assert (nu:derives G (nf Q (p 2) u)).
 { eapply (ArithmeticFusedHigherSelectedLeaf.captured G leaf_kind Q (shr v q)(shr v q0)(shr v q0)(p 2)(p 12)u F V k0 z0 f0 a0 outer name A0 b0);
   [exact (ArithmeticCapturedIntermediate.model _ _ _ _ _ Place)|exact frame0|exact frame1|exact Cap|exact unit|exact rd|exact old|exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ C)))|exact head|exact U|].
   intros J g N move mn result;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
   pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ move Place) as pl;destruct pl as [mq fromC toC sx nx bs bn wi st].
   pose proof (move _ depth) as dp;pose proof (move _ size) as sz;cbn [rename_formula] in sz;rewrite ArithmeticTermTowerBounds.iterate_rename in sz.
   eapply ArithmeticCapturedIntermediate.normal;[exact mn|exact mq|exact sx|exact nx| |exact sz|exact result].
   eapply transitive;[exact dp|apply ArithmeticTermTowerBounds.increasing]. }
 exact (ArithmeticGuardedCapturedTwoDigit.at_digit G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0 O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C nu S T U Cap Two grade).
Qed.
End ArithmeticFusedHigherSelectedDigit.
Print Assumptions ArithmeticFusedHigherSelectedDigit.at_digit.
