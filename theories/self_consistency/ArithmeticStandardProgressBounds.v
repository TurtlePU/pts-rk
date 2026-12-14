(** A proved elementary envelope for the actual changed source in standard progress. Existing annotated-constructor envelopes close the recursion; all new Head/Standard/normal-step queries fit one fixed finite carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalStepProgram ArithmeticStandardProgram ArithmeticExponentLaws ArithmeticTreeCodes.
Module ArithmeticStandardProgressBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition fields B:=Add B B.
Definition exponent B n u:=ArithmeticShiftEnvelopes.exponent (Add B n) u.
Definition uniform B:=ArithmeticShiftEnvelopes.exponent (fields B) (fields B).
Definition limit B:=Exp (level 5 (uniform B)).
Definition output B n u s:=envelope (exponent B n u) s.
Lemma exponent_rename B n u f : rename_term f (exponent B n u)=exponent (rename_term f B) (rename_term f n) (rename_term f u).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma exponent_subst B n u f : subst_term f (exponent B n u)=exponent (subst_term f B) (subst_term f n) (subst_term f u).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma uniform_rename B f : rename_term f (uniform B)=uniform (rename_term f B).
Proof. unfold uniform,fields;rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma uniform_subst B f : subst_term f (uniform B)=uniform (subst_term f B).
Proof. unfold uniform,fields;rewrite ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,uniform_rename;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,uniform_subst;reflexivity. Qed.
Lemma output_bounded B n u s : bounded (output B n u s).
Proof. constructor. Qed.
Lemma output_rename B n u s f : rename_formula f (output B n u s)=output (rename_term f B) (rename_term f n) (rename_term f u) (rename_term f s).
Proof. unfold output;rewrite envelope_rename,exponent_rename;reflexivity. Qed.
Lemma output_subst B n u s f : subst_formula f (output B n u s)=output (subst_term f B) (subst_term f n) (subst_term f u) (subst_term f s).
Proof. unfold output;rewrite ArithmeticNaturalTotality.envelope_subst,exponent_subst;reflexivity. Qed.
Definition original G B n u s (HS:derives G (Le s B)) : derives G (output B n u s).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HS|eapply transitive;apply extend_right]. Defined.
Definition output_uniform G B n u s (HN:derives G (Le n B)) (HU:derives G (Le u B)) (HS:derives G (output B n u s)) :
 derives G (envelope (uniform B) s).
Proof. eapply enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply ArithmeticAdditionOrder.right_monotone;exact HN|eapply transitive;[exact HU|apply extend_right]]|exact HS]. Defined.
Definition original_uniform G B s (HS:derives G (Le s B)) : derives G (envelope (uniform B) s).
Proof. apply ArithmeticShiftEnvelopes.field_envelope;eapply transitive;[exact HS|apply extend_right]. Defined.
Definition call_bound G B op xs (HL:length xs<=4) (HX:field_envelopes G (uniform B) xs) : derives G (Le (invoke op xs) (limit B)).
Proof.
 eapply transitive;[apply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|exact HX]|].
 apply ArithmeticExponentLaws.monotone.
 destruct xs as [|a [|b [|c [|d [|e xs]]]]];try (cbn in HL;exfalso;lia);
 first [apply reflexive|apply level_increases with (k:=1)|apply level_increases with (k:=2)|apply level_increases with (k:=3)|apply level_increases with (k:=4)].
Defined.
Definition source_cover G B : derives G (Le B (limit B)).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G Natural [B] 0)|].
 apply call_bound;[cbn;lia|split;[apply original_uniform,reflexive|exact tt]]. Defined.
Definition result_cover G B n u s (HN:derives G (Le n B)) (HU:derives G (Le u B)) (HS:derives G (output B n u s)) : derives G (Le s (limit B)).
Proof. eapply transitive;[apply extend_right|eapply transitive;[exact (output_uniform G B n u s HN HU HS)|]].
 apply ArithmeticExponentLaws.monotone,level_increases.
Defined.
Definition nonlambda_bound G B t (HT:derives G (Le t B)) : derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) (limit B)).
Proof. apply call_bound;[cbn;lia|split;[apply original_uniform;exact HT|exact tt]]. Defined.
Definition step_bound G B n t u s (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HU:derives G (Le u B)) (HS:derives G (output B n u s)) :
 derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;s]) (limit B)).
Proof. apply call_bound;[cbn;lia|split;[apply original_uniform;exact HN|split;[apply original_uniform;exact HT|split;[exact (output_uniform G B n u s HN HU HS)|exact tt]]]]. Defined.
Definition standard_bound G B n u s k (HN:derives G (Le n B)) (HU:derives G (Le u B)) (HK:derives G (Le k B)) (HS:derives G (output B n u s)) :
 derives G (Le (ArithmeticStandardProgram.query n s k u) (limit B)).
Proof. apply call_bound;[cbn;lia|split;[apply original_uniform;exact HN|split;[exact (output_uniform G B n u s HN HU HS)|split;[apply original_uniform;exact HK|split;[apply original_uniform;exact HU|exact tt]]]]]. Defined.
Definition identity_bound G B n u s (HN:derives G (Le n B)) (HU:derives G (Le u B)) (HS:derives G (output B n u s)) :
 derives G (Le (ArithmeticStandardProgram.query n s Zero s) (limit B)).
Proof. apply call_bound;[cbn;lia|split;[apply original_uniform;exact HN|split;[exact (output_uniform G B n u s HN HU HS)|split;[apply original_uniform,ArithmeticOrderDeductions.zero|split;[exact (output_uniform G B n u s HN HU HS)|exact tt]]]]]. Defined.
Definition child_parameter G q B n : derives G (Eq (Add B (ArithmeticBinaryConstructors.next q n)) (ArithmeticBinaryConstructors.next q (Add B n))).
Proof. destruct q;cbn [ArithmeticBinaryConstructors.next];[apply arithmetic,addition_successor|apply arithmetic,addition_successor|apply eq_reflexivity]. Defined.
Definition node G q B n a b x y (HX:derives G (output B n a x)) (HY:derives G (output B (ArithmeticBinaryConstructors.next q n) b y)) :
 derives G (output B n (binary (tag q) a b) (binary (tag q) x y)).
Proof.
 apply ArithmeticShiftNodeEnvelopes.binary_envelope;[exact HX|].
 eapply right_equality;[|exact HY].
 apply exponential,exponential;unfold ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent.
 apply multiplication;[apply eq_reflexivity|apply successor,addition;[apply child_parameter|apply eq_reflexivity]].
Defined.

End ArithmeticStandardProgressBounds.
