(** At an actual adjacent return the operand grade is strictly below the
    preceding classifier grade, including on retained-lambda transitions.
    Hence a preceding classifier at grade two already pays the complete
    next typing endpoint from the two physical readbacks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticGuardedMixedChain
 ArithmeticGuardedReturnPlateau ArithmeticGuardedCapturedOne ArithmeticGuardedCapturedStream ArithmeticGuardedCapturedAlignment
 ArithmeticCapturedLowerEntry ArithmeticCapturedIntermediate ArithmeticGuardedSourceReserve ArithmeticFusedContractedPriceOrigins
 ArithmeticSourceTypedEndpoint ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom
 ArithmeticCapturedSourceApplication ArithmeticSourceApplicationObservations ArithmeticGuardedReturnedGrade ArithmeticTypedEnvironmentSyntax
 ArithmeticGuardedStreamStart ArithmeticGuardedReturnStream ArithmeticDigitBounds.
Module ArithmeticGuardedCapturedTwo.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation link:=ArithmeticGuardedMixedChain.link. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation reserve:=ArithmeticGuardedCapturedOne.reserve.
Local Abbreviation cap:=ArithmeticGuardedCapturedStream.cap. Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one).
Local Abbreviation lam:=(binary TLam). Local Abbreviation beta:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation app:=ArithmeticSourceApplicationObservations.observations.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in field t].
Local Lemma priced:384+13669<=16384. Proof. apply Nat.leb_le;vm_compute;reflexivity. Qed.
Definition beta_reserve G e a b c r d i k w p wa wc wt wx v q j h u z
 (o:beta G e a b c r d i k w p wa wc wt wx v q j h u z):derives G (reserve (at_model b) v).
Proof. exact (ArithmeticGuardedSourceReserve.beta_price 13669 priced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o). Defined.
Definition application_reserve G b e mid stop r d h C p w s mode v q j k u z
 (o:app G b e mid stop r d h C p w s mode v q j k u z):derives G (reserve (at_model stop) v).
Proof. exact (and_right _ _ _ (ArithmeticFusedContractedPriceOrigins.application 13669 priced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)). Defined.
Section Edge.
Context (G:list formula)(k l i j:term)(e:link G k l i j).
Let Q:=ArithmeticGuardedMixedChain.target _ _ _ _ _ e. Let s:=ArithmeticGuardedMixedChain.new _ _ _ _ _ e.
Definition operand:derives G (Le (Succ (s 8)) i).
Proof.
 pose (parts:=ArithmeticGuardedReturnPlateau.next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticGuardedMixedChain.common _ _ _ _ _ e)
 (ArithmeticGuardedMixedChain.old_in _ _ _ _ _ e) (ArithmeticGuardedMixedChain.new_in _ _ _ _ _ e)
 (ArithmeticGuardedMixedChain.first _ _ _ _ _ e) (ArithmeticGuardedMixedChain.second _ _ _ _ _ e)
 (ArithmeticGuardedMixedChain.depth _ _ _ _ _ e) (ArithmeticGuardedMixedChain.ctx _ _ _ _ _ e) (ArithmeticGuardedMixedChain.classifier _ _ _ _ _ e)).
 exact (right_equality _ _ _ _ (ArithmeticGuardedMixedChain.old_grade _ _ _ _ _ e) (and_left _ _ _ parts)).
Defined.
Definition at_two Z v n D V u z (ev:derives G (ArithmeticGuardedCapturedStream.evidence _ _ _ _ _ e n D V u z (cap v)))
 (mz:derives G (conditions Z))(budget:derives G (reserve Z v))(two_or_less:derives G (Le i two)):
 derives G (typed Z (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply ArithmeticGuardedCapturedOne.result;[exact (ArithmeticGuardedMixedChain.checked _ _ _ _ _ e)|exact mz|field ev|field ev|exact budget|
 exact (ArithmeticGuardedMixedChain.second _ _ _ _ _ e)|apply ArithmeticDiscreteOrder.reflects;exact (transitive _ _ _ _ operand two_or_less)].
Defined.
Definition fresh (neutral:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda (ArithmeticGuardedMixedChain.body _ _ _ _ _ e)))):
 derives G (Le i ((ArithmeticGuardedMixedChain.old _ _ _ _ _ e) 8)).
Proof.
 pose (old:=ArithmeticGuardedStreamStart.transfer _ _ _ _ _ _ _ _ _ (ArithmeticGuardedMixedChain.old_in _ _ _ _ _ e) (ArithmeticGuardedMixedChain.first _ _ _ _ _ e)).
 pose (grade:=ArithmeticGuardedReturnedGrade.limits _ _ _ _ _ _ _ _ _ _ (ArithmeticGuardedMixedChain.common _ _ _ _ _ e) old neutral
 (ArithmeticGuardedMixedChain.operator_eq _ _ _ _ _ e)).
 exact (left_equality _ _ _ _ (ArithmeticGuardedMixedChain.old_grade _ _ _ _ _ e) grade).
Defined.
Definition at_fresh Z v n D V u z (ev:derives G (ArithmeticGuardedCapturedStream.evidence _ _ _ _ _ e n D V u z (cap v)))
 (mz:derives G (conditions Z))(budget:derives G (reserve Z v))
 (neutral:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda (ArithmeticGuardedMixedChain.body _ _ _ _ _ e))))
 (grade:derives G (Le ((ArithmeticGuardedMixedChain.old _ _ _ _ _ e) 8) two)):
 derives G (typed Z (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof. apply (at_two _ _ _ _ _ _ _ ev mz budget);exact (transitive _ _ _ _ (fresh neutral) grade). Defined.
Definition at_prefix Z v n D V u z start pos tick (ev:derives G (ArithmeticGuardedCapturedStream.evidence _ _ _ _ _ e n D V u z (cap v)))
 (mz:derives G (conditions Z))(budget:derives G (reserve Z v))(grade:derives G (Le start two))
 (prefix:derives G (ArithmeticGuardedReturnStream.progress (Succ(cap v)) start pos k i tick)):
 derives G (typed Z (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof. apply (at_two _ _ _ _ _ _ _ ev mz budget);eapply transitive;[|exact grade].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (and_left _ _ _ prefix)]. Defined.
End Edge.
Section Actual.
Context (G:list formula) (e:nat->term) a b c r d i k w p wa wc wt wx v q j h u z
 (o:beta G e a b c r d i k w p wa wc wt wx v q j h u z).
Let src:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o.
Definition returned Q s body raw tr cls trace (pl:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (old:derives G (row Q s body raw tr cls trace))(low:derives G (Le (s 8) one)):
 derives G (typed (at_model b)(s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply ArithmeticGuardedCapturedOne.result;[exact (ArithmeticCapturedIntermediate.model _ _ _ _ _ pl)|exact (ArithmeticSourceBetaCommonRoom.target_model _ _ _ _ _ _ src)|
 exact (ArithmeticCapturedIntermediate.syntax_bound_paid _ _ _ _ _ pl)|exact (ArithmeticCapturedIntermediate.normal_bound_paid _ _ _ _ _ pl)|
 exact (beta_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)|exact old|exact low].
Defined.
Definition advance s body raw tr cls trace count V next Z grade ann t X (old:derives G (row (at_model w) s body raw tr cls trace))
 (low:derives G (Le (s 8) one))(out:derives G (Eq next (lam ann t)))
 (go:ArithmeticGuardedCapturedStream.continuation G count (s 10)(s 0)(s 1) V next Z (cap v) X):
 ArithmeticCapturedSourceApplication.detailed G (at_model w)(at_model b) v (s 0)(s 1)(s 5) V next Z grade X.
Proof.
 eapply ArithmeticGuardedCapturedAlignment.from_destination;[exact old| |exact out|exact go].
 eapply and_left;eapply ArithmeticGuardedCapturedOne.result;[exact (ArithmeticSourceBetaCommonRoom.source_model _ _ _ _ _ _ src)|
 exact (ArithmeticSourceBetaCommonRoom.target_model _ _ _ _ _ _ src)| | |exact (beta_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)|exact old|exact low].
 all:eapply transitive;[first [exact (ArithmeticSourceBetaCommonRoom.syntax_paid _ _ _ _ _ _ src)|exact (ArithmeticSourceBetaCommonRoom.normal_paid _ _ _ _ _ _ src)]|apply ArithmeticTermTowerBounds.increasing].
Defined.
End Actual.
End ArithmeticGuardedCapturedTwo.
Print Assumptions ArithmeticGuardedCapturedTwo.at_two.
Print Assumptions ArithmeticGuardedCapturedTwo.advance.
