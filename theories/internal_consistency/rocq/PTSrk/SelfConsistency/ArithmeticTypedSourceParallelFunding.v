(** The application and beta reserves fund the typed simultaneous replacement
    setup and one complete parallel sweep for each admitted rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticAdditionOrder ArithmeticDigitBounds
 ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticNumeralDeductions ArithmeticAdditionCancellation
 ArithmeticAdditionAssociativity ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceBetaReserve ArithmeticTowerFixedIteration
 ArithmeticParallelRoundResources ArithmeticParallelTypedSpines ArithmeticParallelRoundsCertificate ArithmeticBoundedDigits
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticTypedSourceApplicationWindow ArithmeticSourceBinderSchedule
 ArithmeticSourceBetaWindow ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticTypedSourceGradeOrigins
 ArithmeticTypedSourceApplicationRules ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticClauseInvariant
 ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticSourceTreeInduction ArithmeticTowerSyntax ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBoundedSupport
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceBinderPackets ArithmeticSourceBinderLayout.
Module ArithmeticTypedSourceParallelFunding.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation advance:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation cube:=ArithmeticTypedSourceApplicationReserve.cube.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation paid:=ArithmeticParallelTypedSpines.paid.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition charge G k j v r d scale (L:derives G (Le (numeral k) (Add r d))) (V:derives G (Le v (Add r d)))
 (S:derives G (Le (numeral 27) scale)):
 derives G (Le (last (advance k j) v) (Add j (Mul scale (cube (Add r d))))).
Proof.
 set (x:=Add r d).
 unfold ArithmeticParallelRoundResources.last.
 eapply left_equality;[apply symmetry;eapply ArithmeticEquality.transitivity;[apply addition_left,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionAssociativity.associative]|].
 apply ArithmeticAdditionOrder.right_monotone.
 eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact L|apply ArithmeticProductComparison.monotone;[apply reflexive|exact V]]|].
 eapply left_equality;[eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.successor_left|apply ArithmeticAdditionOrder.commutative]|].
 apply ArithmeticProductComparison.monotone;[exact S|apply ArithmeticTypedSourceApplicationReserve.grows].
Defined.
Definition window (e:nat->term) mid stop offset v:=let j:=advance offset (index mid) in let w:=ArithmeticTermTowerBounds.iterate offset (digit mid) in
 And (Le (last (advance 306 j) v) (index stop)) (paid (e 3) (e 5) (e 6) j w v).
Definition terminal G (e:nat->term) mid stop r d v scale offset (K:306+offset<=4096) (SG:derives G (supplied e))
 (R:derives G (Le (numeral 4096) r)) (V:derives G (Le v (Add r d))) (S:derives G (Le (numeral 27) scale))
 (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (E:derives G (ends e stop))
 (L:derives G (Le (Add (index mid) (Mul scale (cube (Add r d)))) (index stop))):
 derives G (window e mid stop offset v).
Proof.
 assert (IN:derives G (Le (last (advance 306 (advance offset (index mid))) v) (index stop))).
 { eapply transitive;[eapply (charge G (306+offset) (index mid) v r d scale);[|exact V|exact S]|exact L].
   eapply transitive;[apply (ArithmeticNumeralDeductions.order 4096 (306+offset));exact K|];eapply transitive;[exact R|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (END:derives G (Le (last (advance 306 (advance offset (index mid))) v) (e 3))) by (eapply transitive;[exact IN|exact (and_left _ _ _ (and_left _ _ _ E))]).
 apply and_intro;[exact IN|apply and_intro;[exact END|]].
 eapply (ArithmeticSourceStageConstruction.fixed offset G e (index mid) (digit mid));[exact SG|exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))|].
 eapply transitive;[|exact END];eapply transitive;[apply (ArithmeticSourceBinderLayout.ordered 306)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
(** This is exactly the rank guard in both graded application support clauses. *)
Theorem application G offset (K:306+offset<=4096) b (e:nat->term) mid stop r d z C (p:nat->term) rounds
 (E:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r))
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (L:derives G (Le (Add (index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (index stop)))
 (V:derives G (Le rounds d)):
 derives G (window e mid stop offset rounds).
Proof.
 eapply (terminal G e mid stop r d rounds (numeral 2048) offset K SG);[|eapply transitive;[exact V|apply ArithmeticDigitBounds.extend_left]|apply (ArithmeticNumeralDeductions.order 2048 27);lia|exact F|exact O|exact L].
 eapply right_equality;[exact E|];destruct b;apply ArithmeticTypedSourceApplicationReserve.rule.
Qed.
Theorem application_data G offset (K:306+offset<=4096) b (e:nat->term) mid stop r d z C (p w:nat->term) P mode
 (E:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r))
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (L:derives G (Le (Add (index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (index stop)))
 (M:derives G (ArithmeticHereditaryNormalSetup.conditions P)) (D:derives G (ArithmeticTypedSourceApplicationCases.data P p mode w))
 (H:derives G (ArithmeticTypedSourceGradeCertificate.grade P (p 0) (p 1) (ArithmeticTypedSourceBinderPackets.pi (p 6) (p 7)) d)):
 derives G (window e mid stop offset (Succ (w 15))).
Proof.
 eapply application;[exact K|exact E|exact SG|exact F|exact O|exact L|eapply and_left;eapply ArithmeticTypedSourceGradeCertificate.product;[exact M|apply ArithmeticTypedSourceBoundedSupport.same_context;exact M|exact D|exact H]].
Qed.
(** The domain grade is a literal field of the beta rule; the same
    estimate pays even its successor number of simultaneous sweeps. *)
Theorem beta G offset (K:306+offset<=4096) (e:nat->term) a b c r d u v w (p:nat->term) (T:ArithmeticSourceBinderTrip.trip G e a b d u v w)
 (O:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p)) (B:derives G (ArithmeticSourceBinderDomain.basis false e a d p)):
 derives G (window e w b offset (Succ (p 12))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ O)) as EQ.
 assert (G0:derives G (Le (Succ (p 12)) r)).
 { eapply right_equality;[exact EQ|];exact (ArithmeticTypedSourceGradeOrigins.written G (e 0) (e 1) (ArithmeticCheckerProgram.nc 11)
   [p 0;p 1;p 5;p 7;p 9;p 17;p 11;p 13] 6 (p 12) (and_left _ _ _ B) ltac:(cbn;lia) ltac:(get B)). }
 eapply (terminal G e w b r d (Succ (p 12)) (numeral 1024) offset K (ArithmeticSourceBinderTrip.segment T));[|eapply transitive;[exact G0|apply ArithmeticAdditionCancellation.extend_right]|apply (ArithmeticNumeralDeductions.order 1024 27);lia|exact (ArithmeticSourceBinderTrip.body_paid T)|exact (ArithmeticSourceBinderTrip.last T)|].
 - eapply right_equality;[exact EQ|apply ArithmeticTypedSourceApplicationReserve.rule].
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ O))))].
   rewrite (ArithmeticSourceBinderTrip.body_at T);unfold ArithmeticSourceBinderSchedule.finish.
   eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Definition scoped G (e:nat->term) j w n x v U R (M:derives G (ArithmeticCheckerFacts.model U R (Succ U))) (SG:derives G (supplied e))
 (P:derives G (paid (e 3) (e 5) (e 6) j w v)) (B:derives G (Le (Add n x) w))
 (S:derives G (ArithmeticCheckerFacts.fact R (Succ U) ArithmeticCheckerProgram.Scope [n;x])):
 derives G (ArithmeticParallelRoundsCertificate.certificate (e 3) (e 4) (e 5) (e 6) n x v).
Proof.
 eapply ArithmeticParallelRoundsCertificate.total;[exact M|exact SG| |eapply and_right;exact P|exact B|exact S].
 eapply transitive;[|exact (and_left _ _ _ P)];apply ArithmeticAdditionOrder.left_monotone.
 eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End ArithmeticTypedSourceParallelFunding.
Print Assumptions ArithmeticTypedSourceParallelFunding.application.
Print Assumptions ArithmeticTypedSourceParallelFunding.application_data.
Print Assumptions ArithmeticTypedSourceParallelFunding.beta.
Print Assumptions ArithmeticTypedSourceParallelFunding.scoped.
