(** The original beta-source application rule at every positive operand
    grade when the terminal argument of the internal application is
    neutral. Its actual subject and classifier receive the original typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceTypedEndpoint ArithmeticParallelPassBounds
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticSelectedSourceHistories ArithmeticCapturedApplicationOrigin
 ArithmeticCapturedSourceApplication ArithmeticCapturedIntermediate ArithmeticTypedSourceTransfer ArithmeticNeutralLiteralEndpoint ArithmeticCapturedDependentApplication
 ArithmeticTermTowerBounds ArithmeticGuardedReturnedApplication ArithmeticGuardedJointCursor ArithmeticGuardedJointNeutralNormal ArithmeticGuardedCapturedNeutralNormal
 ArithmeticGuardedTimedApplication ArithmeticGuardedSourceChildTyping.
Module ArithmeticGuardedJointNeutralRule.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticParallelPassObservation.ren. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation app:=(binary TApp).
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation cursor:=ArithmeticGuardedJointCursor.cursor. Local Abbreviation history:=ArithmeticCapturedApplicationOrigin.history. Local Abbreviation smaller:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition normal_at G Q e a b c r d i k w p wa wc wt wx v q j h u z q0 F V aa bb ca cb k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(P0:derives G (ready v q0))
 (place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (kids:derives G (smaller Q (p 2)(p 3) F V aa bb z ca cb))(neutral:derives G (Not(lambda V)))
 (H0:history G v q q0 (p 2)(p 12)u F V k0 z0 f0 a0)(clock:derives G (cursor (e 3)(e 4)(e 5)(e 6)(p 2) k0 f0 a0)):
 derives G (nf (at_model b)(p 2)u).
Proof.
 destruct H0 as [sf sa sz cap].
 assert (frame0:derives G (frm (shr v q))) by (apply ArithmeticTypedSourceParallelContractum.shared_model;destruct O as [src guard last frame0 t0 c0];exact frame0).
 pose (frame1:=ArithmeticTypedSourceParallelContractum.shared_model G v q0 P0).
 pose (base:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
 pose (depth:=ArithmeticSourceBetaCommonRoom.depth _ _ _ _ _ _ base).
 pose (size:=and_left _ _ _ (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O)).
 assert (H:derives G (ArithmeticGuardedJointNeutralNormal.data Q (shr v q)(shr v q0)(shr v q0)e v(p 2)(p 3)(p 12)u F V k0 z0 f0 a0 aa bb)).
 { destruct place as [mq from0 to0 sx nx bs bn wi st]. unfold ArithmeticGuardedJointNeutralNormal.data,ArithmeticGuardedCapturedNeutralNormal.room.
   repeat first [exact mq|exact frame0|exact frame1|exact cap|exact clock|exact (and_left _ _ _ kids)|exact (and_left _ _ _ (and_right _ _ _ kids))|
   exact neutral|exact sx|exact nx|exact size|solve [eapply transitive;[exact depth|apply ArithmeticTermTowerBounds.increasing]]|apply and_intro]. }
 exact (ArithmeticTypedSourceTransfer.auxiliary G Q (at_model b) ArithmeticNormalizedProgram.Normal [p 2;u] (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ place)
 (ArithmeticGuardedJointNeutralNormal.normal G Q (shr v q)(shr v q0)(shr v q0)e v(p 2)(p 3)(p 12)u F V k0 z0 f0 a0 aa bb H sf sa)).
Qed.
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Definition returned (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (nl:derives G (Not(lambda V)))(H0:history G v q q0 (p 2)(p 12)u F V k0 z0 f0 a0)
 (clock:derives G (cursor (e 3)(e 4)(e 5)(e 6)(p 2)k0 f0 a0)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedSourceChildTyping.select children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K _ O E P0 HF HA).
 intros J g Q aa bb ca cb m pl kids;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ nl) as nl1;unfold Not in nl1;cbn [rename_formula] in nl1;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nl1.
 pose proof (m _ P0) as r1;rewrite ArithmeticParallelPassBounds.ready_rename in r1.
 pose (hh:=ArithmeticCapturedApplicationOrigin.history_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m H0).
 pose proof (m _ clock) as cx;rewrite ArithmeticGuardedJointCursor.cursor_ren in cx.
 eapply (ArithmeticGuardedReturnedApplication.application children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(act g q0)(rn g F)(rn g V)(rn g I)(rn g K) o1);
 [pose proof (m _ E) as eq0;cbn [rename_formula] in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0;exact eq0|
 exact r1|lift m HF ArithmeticSelectedSourceHistories.seen_ren|lift m HA ArithmeticSelectedSourceHistories.seen_ren| |exact nl1].
 eapply (normal_at _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aa bb ca cb _ _ _ _ o1 r1 pl kids nl1 hh cx).
Qed.
Theorem application (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (pos:derives G (Le (Succ Zero)(p 12)))(nl:derives G (Not(lambda V))):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedTimedApplication.literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K _ O E P0 HF HA pos).
 - eapply ArithmeticCapturedDependentApplication.ordinary;[exact children|exact O|exact E|exact P0|exact HF|exact HA].
 - intros J g k0 z0 f0 a0 m sf sa sz cap cx;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
   pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
   eapply (returned children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(act g q0)(rn g F)(rn g V)(rn g I)(rn g K) k0 z0 f0 a0 o1).
   + pose proof (m _ E) as eq0;cbn [rename_formula] in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0;exact eq0.
   + lift m P0 ArithmeticParallelPassBounds.ready_rename.
   + lift m HF ArithmeticSelectedSourceHistories.seen_ren.
   + lift m HA ArithmeticSelectedSourceHistories.seen_ren.
   + pose proof (m _ nl) as n0;unfold Not in n0;cbn [rename_formula] in n0;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in n0;exact n0.
   + constructor;[exact sf|exact sa|exact sz|rewrite <-ArithmeticCapturedApplicationOrigin.reconvert;exact cap].
   + exact cx.
Qed.
End ArithmeticGuardedJointNeutralRule.
Print Assumptions ArithmeticGuardedJointNeutralRule.application.
