(** Both typed histories for a universe body, for every admitted replay
    length. Retyping uses the argument's genuine parent context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame
 ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticSourceBetaSelection ArithmeticSourceBinderTrip ArithmeticSourceBinderPass ArithmeticSourceLocations ArithmeticSourceBetaChildren
 ArithmeticSelectedSourceHistories ArithmeticSelectedSubstitutionLeaves ArithmeticSortEndpointTyping ArithmeticFusedSpineSortResult ArithmeticTypedSourceLeafPackets ArithmeticTypingLeafValues
 ArithmeticAuxiliaryTypingConstructors ArithmeticTypingContext ArithmeticPairDeductions ArithmeticCallBounds ArithmeticOperationLeaves ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceLocalSweeps ArithmeticBoundedDigits ArithmeticTypedModelSyntax.
Module ArithmeticSourceBetaSort.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation zero_sort:=(srt(nc 0)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation result:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition pinned G P q n t a x L r u (M:derives G (conditions P)) (F:derives G (frame q)) (E:derives G (Eq t (srt a))) (N:derives G (norm P n (srt a)))
 (H:derives G (next q n t x L r u)):derives G (Eq u (srt a)).
Proof.
 eapply ArithmeticSelectedSubstitutionLeaves.pinned;[exact M|exact F|exact N|exact H|];intros J f y m h.
 pose proof (m _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticArgumentPruning.unary_rename in ee|-*.
 pose proof (m _ F) as fr;rewrite ArithmeticParallelPassObservation.frame_rename in fr.
 eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (and_left _ _ _ fr)|].
 eapply ArithmeticFactTransport.transport;[|exact h];fields.
Defined.
Definition code G P n D a T (H:derives G (typing P n D (srt a) T)):derives G (Le a (normal_bound P)).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;srt a;T] 2 H)]. Defined.
Theorem reenter G P Q q W n D A C t x a b r L K u z (M:derives G (conditions P)) (MQ:derives G (conditions Q)) (I:derives G (inc P Q))
 (F:derives G (frame q)) (RW:derives G (Le (normal_bound P) W)) (BS:derives G (Le (iterate 256 W)(syntax_bound Q))) (BN:derives G (Le (iterate 256 W)(normal_bound Q)))
 (TX:derives G (typing P n D x A)) (T:derives G (typing P (Succ n)(ext D A) t C)) (C0:derives G (typing P (Succ n)(ext D A) C (srt b))) (E:derives G (Eq t (srt a)))
 (H:derives G (next q n t x L r u)) (Hc:derives G (next q n C x K r z)):derives G (result Q n D u z b).
Proof.
 assert (tt0:derives G (typing P (Succ n)(ext D A)(srt a) C)) by (eapply ArithmeticFactTransport.transport;[|exact T];fields).
 pose proof (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ M) tt0) as cb.
 pose proof (symmetry _ _ _ cb) as bc.
 assert (tc:derives G (typing P (Succ n)(ext D A) zero_sort (srt b))) by (eapply ArithmeticFactTransport.transport;[|exact C0];fields).
 pose proof (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ M) tc) as grade.
 pose proof (ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ M) TX) as wf0.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Wf _ I wf0) as wf.
 assert (nn:derives G (Le n W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;x;A] 0 TX)|exact RW]).
 assert (dd:derives G (Le D W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;x;A] 1 TX)|exact RW]).
 pose proof (ArithmeticSortEndpointTyping.funding G Q P W n D a MQ M BS BN nn dd (transitive _ _ _ _ (code _ _ _ _ _ _ tt0) RW)) as wa.
 pose proof (ArithmeticSortEndpointTyping.funding G Q P W n D (nc 0) MQ M BS BN nn dd (transitive _ _ _ _ (code _ _ _ _ _ _ tc) RW)) as wb.
 pose proof (ArithmeticSortEndpointTyping.any_context _ _ _ _ _ _ _ _ _ wa wf tt0) as ua.
 pose proof (ArithmeticSortEndpointTyping.any_context _ _ _ _ _ _ _ _ _ wb wf tc) as ub.
 pose proof (pinned G Q q n t a x L r u MQ F E (and_right _ _ _ ua) H) as ea.
 pose proof (pinned G Q q n C (nc 0) x K r z MQ F bc (and_right _ _ _ ub) Hc) as eb.
 pose proof (symmetry _ _ _ ea) as ae;pose proof (symmetry _ _ _ eb) as be.
 apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ ua)| |exact (and_right _ _ _ ua)| |exact (and_left _ _ _ ub)| |exact (and_right _ _ _ ub)];fields.
Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z sc (B:ArithmeticSourceBetaSelection.basis G e a b c r d i k w p wa wc wt wx)
 (Digit:derives G (ArithmeticBoundedDigits.digitF (e 6)(e 5)(ArithmeticTypedSourceLocalSweeps.final w (p 12)) v)) (F:derives G (ArithmeticParallelPassBounds.ready v q))
 (E:derives G (Eq (wt 7) (srt sc))) (U:derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j)) (Z:derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h)):
 derives G (result (at_model b) (p 2)(p 3) u z (p 13)).
Proof.
 destruct B as [tr o bg rr da dc dt dx];pose (P:=at_model w);pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid;pose proof (ArithmeticSourceBinderTrip.last tr) as out0.
 assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 assert (MQ:derives G (conditions (at_model b))) by (eapply and_left;do 2 eapply and_right;eapply and_left;exact out0).
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p tr o bg) as win.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ (ArithmeticSourceBinderTrip.segment tr) paid out0 win Digit) as costs.
 pose (n:=p 2);pose (D:=p 3).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P n D (p 5)(p 11) wa M da) as ia.
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ n)(ext D (wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as it.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dx ia) as ix.
 eapply (reenter G P (at_model b)(ArithmeticTypedSourceParallelContractum.shared v q) v n D (wa 7)(wc 7)(wt 7)(wx 7) sc (p 13)(p 12) j h u z);
 [exact M|exact MQ|exact (ArithmeticSourceBinderPass.in_last tr)|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F)|get costs| | |
 eapply ArithmeticTypedSourceImages.typed;exact ix|eapply ArithmeticTypedSourceImages.typed;exact it|eapply ArithmeticTypedSourceImages.typed;exact ic|exact E|eapply and_right;exact U|eapply and_right;exact Z].
 all:eapply transitive;[apply (height_monotone 256 1100);lia|eapply transitive;[do 2 eapply and_right;exact costs|first [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]]].
Qed.
End ArithmeticSourceBetaSort.
Print Assumptions ArithmeticSourceBetaSort.beta.
