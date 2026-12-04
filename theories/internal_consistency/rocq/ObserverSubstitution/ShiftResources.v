(** Under a lambda the original environment code strictly increases. This
    pays for the two nested pairs of the destination environment, even for
    an unbounded number of binders. All bounds are elementary EA terms. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticQuoteSlack ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticNumericEnvelopes
 ArithmeticEnvironmentLiftBudget ArithmeticPolynomialShiftEnvelope ArithmeticPolynomialTermEnvelope
 ArithmeticBinaryConstructors ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticExponentLaws
 ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Record tables:=Tables { raw_bound:term; raw_table:term; old_bound:term; old_table:term;
 new_bound:term; new_table:term; pool:term }.
Definition map_terms (f:term->term) P:=Tables (f (raw_bound P)) (f (raw_table P))
 (f (old_bound P)) (f (old_table P)) (f (new_bound P)) (f (new_table P)) (f (pool P)).
Local Abbreviation budget := ArithmeticEnvironmentLiftBudget.budget.
Local Abbreviation env := ArithmeticPairEnvelope.envelope.
Local Abbreviation ambient := ArithmeticNumericEnvelopes.ambient.
Definition fits P E F:=env (budget (ambient (pool P)) E) F.
Definition exponent P:=budget (ambient (pool P)) (old_bound P).
Definition ceiling P:=Exp (ArithmeticCallEnvelope.level 6 (exponent P)).
Definition models P:=And (model (raw_bound P) (raw_table P) (Succ (raw_bound P)))
 (And (ObservationProgram.model (old_bound P) (raw_table P) (Succ (raw_bound P)) (old_table P))
 (And (ObservationProgram.model (new_bound P) (raw_table P) (Succ (raw_bound P)) (new_table P))
 (And (Le (raw_bound P) (pool P)) (And (Le (old_bound P) (pool P)) (Le (ceiling P) (new_bound P)))))).
Definition old P op xs:=fact (old_table P) (Succ (old_bound P)) op xs.
Definition new P op xs:=fact (new_table P) (Succ (new_bound P)) op xs.
Definition rawf P op xs:=fact (raw_table P) (Succ (raw_bound P)) op xs.
Ltac component h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in component z].
Lemma models_ren P f:rename_formula f (models P)=models (map_terms (rename_term f) P).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,!ArgumentSelection.model_rename;reflexivity. Qed.
Lemma fits_ren P E F f:rename_formula f (fits P E F)=fits (map_terms (rename_term f) P) (rename_term f E) (rename_term f F).
Proof. reflexivity. Qed.
Lemma fits_sub P E F f:subst_formula f (fits P E F)=fits (map_terms (subst_term f) P) (subst_term f E) (subst_term f F).
Proof. reflexivity. Qed.
Definition seed G P E t (L:derives G (Le t (pool P))) : derives G (fits P E t).
Proof. apply ArithmeticEnvironmentLiftBudget.initial; eapply ArithmeticPolynomialShiftEnvelope.below;
 [exact L|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition extend_fit G P E F xs (H:derives G (fits P E F)) (X:derives G (Le xs (pool P))) :
 derives G (fits P (binary GExtend E xs) (binary GExtend F xs)).
Proof.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone,ArithmeticBinaryConstructors.first_bound|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.step_budget|].
 eapply ArithmeticCallEnvelope.enlarge;[apply (ArithmeticPolynomialTermEnvelope.depth_monotone 2 3);lia|].
 unfold binary,unary;apply ArithmeticPairEnvelope.pair_envelope.
 - apply ArithmeticQuoteSlack.literal;[cbn;lia|].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticEnvironmentLiftBudget.small|apply ArithmeticAdditionCancellation.extend_right].
 - apply ArithmeticPairEnvelope.pair_envelope;[exact H|exact (seed G P E xs X)].
Defined.
Definition field G P x (X:derives G (Le x (pool P))) : derives G (env (exponent P) x).
Proof. exact (seed G P (old_bound P) x X). Defined.
Definition destination G P E F (E0:derives G (Le E (old_bound P))) (H:derives G (fits P E F)):
 derives G (env (exponent P) F).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone;exact E0|exact H]. Defined.
Definition price G P op xs (M:derives G (models P)) (arity:length xs<=5)
 (fields:ArithmeticCallEnvelope.field_envelopes G (exponent P) xs) : derives G (Le (invoke op xs) (new_bound P)).
Proof. eapply transitive;[|component M]. eapply transitive;[apply ArithmeticCallEnvelope.call_bound;
 [apply ArithmeticEnvironmentLiftBudget.small|exact fields]|].
 apply ArithmeticExponentLaws.monotone,ArithmeticPolynomialTermEnvelope.depth_monotone;lia.
Defined.
Definition within G P t (M:derives G (models P)) (H:derives G (env (exponent P) t)) : derives G (Le t (new_bound P)).
Proof. eapply transitive;[|component M];unfold ceiling;eapply transitive;[|apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_increases].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact H]. Defined.
Definition copy G P op xs (M:derives G (models P)) (F:derives G (old P op xs)) : derives G (new P op xs).
Proof.
 assert (V:derives G (Le (old_bound P) (new_bound P))) by (apply within;[exact M|apply field;component M]).
 apply and_intro;[eapply transitive;[exact (and_left _ _ _ F)|apply ArithmeticSuccessorDeductions.successor_monotone,V]|].
 eapply ArithmeticPositiveMonotonicity.use_included;
 [eapply (ArithmeticRelativeModelCarrier.included_models G ObservationProgram.program);[exact V|apply reflexive|
     unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|component M|component M]|
  exact (and_left _ _ _ F)|exact (and_right _ _ _ F)].
Defined.
Definition old_field G P op xs i (D:derives G (old P op xs)):derives G (Le (nth i xs Zero) (old_bound P)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ i D). Defined.
Definition raw_field G P op xs i (D:derives G (rawf P op xs)):derives G (Le (nth i xs Zero) (raw_bound P)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ i D). Defined.
Print Assumptions extend_fit.
Print Assumptions copy.
