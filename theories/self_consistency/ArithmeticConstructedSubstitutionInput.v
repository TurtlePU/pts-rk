(** The original inputs to counted substitution: four source models, the substitution index, original scopes and the two original Standard paths. No auxiliary model, substitution output, node-count witness or transport theorem is a premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticModelTelescope ArithmeticStandardProgram.
Module ArithmeticConstructedSubstitutionInput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope.
Definition inputs B R N H S n k u v l t j s:=And (certificate (Original B) R) (And (certificate (Normalized B R B) N) (And (certificate (Head B N B) H) (And (certificate (Standard B H B) S) (And (Le k n) (And (fact R (Succ B) Scope [n;u]) (And (fact R (Succ B) Scope [n;v]) (And (ArithmeticStandardProgram.fact B S n u l v) (And (fact R (Succ B) Scope [Succ n;s]) (ArithmeticStandardProgram.fact B S (Succ n) t j s))))))))).
Lemma inputs_rename B R N H S n k u v l t j s f : rename_formula f (inputs B R N H S n k u v l t j s)=inputs (rename_term f B) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f n) (rename_term f k) (rename_term f u) (rename_term f v) (rename_term f l) (rename_term f t) (rename_term f j) (rename_term f s).
Proof. unfold inputs;cbn [rename_formula];rewrite !certificate_rename,!fact_rename,!ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma inputs_subst B R N H S n k u v l t j s f : subst_formula f (inputs B R N H S n k u v l t j s)=inputs (subst_term f B) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f n) (subst_term f k) (subst_term f u) (subst_term f v) (subst_term f l) (subst_term f t) (subst_term f j) (subst_term f s).
Proof. unfold inputs;cbn [subst_formula];rewrite !certificate_subst,!fact_subst,!ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma inputs_bounded B R N H S n k u v l t j s : bounded (inputs B R N H S n k u v l t j s).
Proof. unfold inputs.
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[constructor|].
apply bounded_and;[apply fact_bounded|].
apply bounded_and;[apply fact_bounded|].
apply bounded_and;[apply ArithmeticStandardProgram.fact_bounded|].
apply bounded_and;[apply fact_bounded|].
apply ArithmeticStandardProgram.fact_bounded. Qed.
Definition original_model G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (certificate (Original B) R).
Proof. eapply and_left;exact HI. Defined.
Definition normal_model G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (certificate (Normalized B R B) N).
Proof. eapply and_left;do 1 eapply and_right;exact HI. Defined.
Definition head_model G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (certificate (Head B N B) H).
Proof. eapply and_left;do 2 eapply and_right;exact HI. Defined.
Definition standard_model G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (certificate (Standard B H B) S).
Proof. eapply and_left;do 3 eapply and_right;exact HI. Defined.
Definition index G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (Le k n).
Proof. eapply and_left;do 4 eapply and_right;exact HI. Defined.
Definition left_scope G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (fact R (Succ B) Scope [n;u]).
Proof. eapply and_left;do 5 eapply and_right;exact HI. Defined.
Definition right_scope G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (fact R (Succ B) Scope [n;v]).
Proof. eapply and_left;do 6 eapply and_right;exact HI. Defined.
Definition replacement G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (ArithmeticStandardProgram.fact B S n u l v).
Proof. eapply and_left;do 7 eapply and_right;exact HI. Defined.
Definition target_scope G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (fact R (Succ B) Scope [Succ n;s]).
Proof. eapply and_left;do 8 eapply and_right;exact HI. Defined.
Definition body G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (ArithmeticStandardProgram.fact B S (Succ n) t j s).
Proof. do 9 eapply and_right;exact HI. Defined.
Definition introduce G B R N H S n k u v l t j s
 (H0:derives G (certificate (Original B) R))
 (H1:derives G (certificate (Normalized B R B) N))
 (H2:derives G (certificate (Head B N B) H))
 (H3:derives G (certificate (Standard B H B) S))
 (H4:derives G (Le k n))
 (H5:derives G (fact R (Succ B) Scope [n;u]))
 (H6:derives G (fact R (Succ B) Scope [n;v]))
 (H7:derives G (ArithmeticStandardProgram.fact B S n u l v))
 (H8:derives G (fact R (Succ B) Scope [Succ n;s]))
 (H9:derives G (ArithmeticStandardProgram.fact B S (Succ n) t j s))
 : derives G (inputs B R N H S n k u v l t j s).
Proof. unfold inputs;apply and_intro;[exact H0|];apply and_intro;[exact H1|];apply and_intro;[exact H2|];apply and_intro;[exact H3|];apply and_intro;[exact H4|];apply and_intro;[exact H5|];apply and_intro;[exact H6|];apply and_intro;[exact H7|];apply and_intro;[exact H8|];exact H9. Defined.

End ArithmeticConstructedSubstitutionInput.
