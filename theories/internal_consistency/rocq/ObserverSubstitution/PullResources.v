(** A retraction can use the incoming observer unchanged. The only width inequality
    allows the very same deduction to target a larger already available observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticQuoteSlack ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticNumericEnvelopes
 ArithmeticEnvironmentLiftBudget ArithmeticPolynomialShiftEnvelope ArithmeticPolynomialTermEnvelope
 ArithmeticBinaryConstructors ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticExponentLaws
 ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ObserverSubstitution Require Import ShiftResources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition ready P:=And (model (raw_bound P) (raw_table P) (Succ (raw_bound P)))
 (And (ObservationProgram.model (old_bound P) (raw_table P) (Succ (raw_bound P)) (old_table P))
 (And (ObservationProgram.model (new_bound P) (raw_table P) (Succ (raw_bound P)) (new_table P))
 (Le (old_bound P) (new_bound P)))).
Lemma ready_ren P f:rename_formula f (ready P)=ready (map_terms (rename_term f) P).
Proof. unfold ready;cbn [rename_formula];rewrite model_rename,!ArgumentSelection.model_rename;reflexivity. Qed.
Definition from_models G P (M:derives G (models P)):derives G (ready P).
Proof. apply and_intro;[component M|apply and_intro;[component M|apply and_intro;[component M|]]].
 apply within;[exact M|apply field;component M]. Qed.
Definition same W R V H:=Tables W R V H V H Zero.
Lemma in_place G W R V H (raw:derives G (model W R (Succ W))) (obs:derives G (ObservationProgram.model V R (Succ W) H)):
 derives G (ready (same W R V H)).
Proof. apply and_intro;[exact raw|apply and_intro;[exact obs|apply and_intro;[exact obs|apply reflexive]]]. Qed.
Definition copy G P op xs (M:derives G (ready P)) (F:derives G (old P op xs)) : derives G (new P op xs).
Proof.
 assert (V:derives G (Le (old_bound P) (new_bound P))) by (component M).
 apply and_intro;[eapply transitive;[exact (and_left _ _ _ F)|apply ArithmeticSuccessorDeductions.successor_monotone,V]|].
 eapply ArithmeticPositiveMonotonicity.use_included;
 [eapply (ArithmeticRelativeModelCarrier.included_models G ObservationProgram.program);[exact V|apply reflexive|
     unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|component M|component M]|
  exact (and_left _ _ _ F)|exact (and_right _ _ _ F)].
Defined.

