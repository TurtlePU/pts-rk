(** Construct singleton histories and append an actual predecessor step. The table range, length bound and global elementary storage bound are internal EA deductions, and bounded history witnesses are introduced explicitly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalStepProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitConstructors ArithmeticTableAppend ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticExponentLaws ArithmeticWitnessAssignments.
Module ArithmeticNormalHistoryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax.
Definition digit_width G M u (HU:derives G (Le u M)) : derives G (Le (Succ u) (Exp (width M))).
Proof. eapply transitive;[apply successor_monotone;exact HU|apply forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition zero_power G b : derives G (Eq (Exp (Mul b Zero)) (Succ Zero)).
Proof. eapply transitivity;[apply exponential;apply arithmetic,multiplication_zero|apply arithmetic,exponent_zero]. Defined.
Definition singleton_digit G M c (HC:derives G (Le c M)) : derives G (digitF c (width M) Zero c).
Proof.
 eapply (ArithmeticDigitConstructors.bounded_introduce G c (width M) Zero c c Zero Zero).
 - apply symmetry;eapply transitivity;[apply arithmetic,addition_zero|].
   eapply transitivity;[apply multiplication_left,zero_power|].
   eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
 - eapply right_equality;[apply symmetry,zero_power|apply reflexive].
 - apply symmetry;eapply transitivity;[apply addition_left;apply arithmetic,multiplication_zero|apply ArithmeticAdditionOrder.left_zero].
 - apply digit_width;exact HC.
Defined.
Definition singleton G M Q n c (HC:derives G (Le c M)) : derives G (history M Q n c c Zero c).
Proof.
 unfold history;apply and_intro;[apply ArithmeticOrderDeductions.zero|].
 apply and_intro;[unfold limit;eapply right_equality;[apply exponential,symmetry,ArithmeticMultiplicationLaws.one_right|apply digit_width;exact HC]|].
 apply and_intro;[apply singleton_digit;exact HC|apply and_intro;[apply singleton_digit;exact HC|apply past_zero]].
Defined.
Definition extend G M Q n u v c l L (HH:derives G (history M Q n v c l L)) (HL:derives G (Le (Succ l) M)) (HF:derives G (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (history M Q n u c (Succ l) (append M L l u)).
Proof.
 assert (HU:derives G (Le (Succ u) (Exp (width M)))) by (apply digit_width;apply reflects;exact (field_bound G Q (Succ M) Context [n;u;v] 1 HF)).
 pose proof (table_range G M Q n v c l L HH) as HT.
 unfold history;apply and_intro;[exact HL|].
 apply and_intro;[apply ArithmeticTableAppend.append_range;[exact HT|exact HU]|].
 apply and_intro;[apply ArithmeticTableAppend.old_digit;[apply successor_monotone,ArithmeticOrderDeductions.zero|exact (initial G M Q n v c l L HH)]|].
 apply and_intro;[apply ArithmeticTableAppend.append_digit;[exact HT|exact HU]|].
 exact (ArithmeticNormalHistoryRows.extend_rows G M Q n L l u v (trace_rows G M Q n v c l L HH) HT HU (last G M Q n v c l L HH) HF).
Defined.
Definition length_storage G M l (HL:derives G (Le l M)) : derives G (Le l (storage M)).
Proof.
 eapply transitive;[exact HL|].
 unfold storage,limit,width;eapply transitive with (t:=Mul (Succ M) (Succ M));[|apply forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[apply successor_right,reflexive|apply ArithmeticDigitBounds.product_lower;apply successor_monotone,ArithmeticOrderDeductions.zero].
Defined.
Definition table_storage G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (Le L (storage M)).
Proof.
 eapply transitive;[apply forget_successor;exact (table_range G M Q n u c l L HH)|].
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;exact (length_bound G M Q n u c l L HH).
Defined.
Definition introduce G M Q n u c i l L (HL:derives G (Le l i)) (HH:derives G (history M Q n u c l L)) : derives G (result M Q n u c i).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun k=>match k with 0=>L|_=>l end)).
 - intros [|[|k]] HK;try lia;[exact (table_storage G M Q n u c l L HH)|apply length_storage;exact (length_bound G M Q n u c l L HH)].
 - rewrite point_subst,!assign_up;apply and_intro;assumption.
Defined.
Definition equal_start G M Q n u c i v (HE:derives G (Eq u v)) (HH:derives G (result M Q n u c i)) : derives G (result M Q n v c i).
Proof. pose proof (eq_subst G u v (result (shift_term M) (shift_term Q) (shift_term n) (Var 0) (shift_term c) (shift_term i))) as H;unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HH). Defined.
Definition stopped G M Q n u c i (HE:derives G (Eq u c)) (HC:derives G (Le c M)) : derives G (result M Q n u c i).
Proof. eapply equal_start;[apply symmetry;exact HE|eapply introduce;[apply ArithmeticOrderDeductions.zero|apply singleton;exact HC]]. Defined.
Definition prepend_point G M Q n u v c i a l L (HI:derives G (Le i M)) (HE:derives G (Eq i (Succ a))) (HF:derives G (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v])) (HH:derives G (point M Q n v c a l L)) : derives G (result M Q n u c i).
Proof.
 assert (HL:derives G (Le (Succ l) i)) by (eapply right_equality;[apply symmetry;exact HE|apply successor_monotone;eapply and_left;exact HH]).
 eapply introduce;[exact HL|eapply extend;[eapply and_right;exact HH|eapply transitive;[exact HL|exact HI]|exact HF]].
Defined.
Definition prepend G M Q n u v c i a (HI:derives G (Le i M)) (HE:derives G (Eq i (Succ a))) (HF:derives G (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v])) (HH:derives G (result M Q n v c a)) : derives G (result M Q n u c i).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (storage M) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (storage M) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula rename_term map] in PHE.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (storage M) G _ HF) as PHF;unfold raise in PHF;rewrite ArithmeticNormalStepProgram.fact_rename in PHF;cbn [rename_formula rename_term map] in PHF.
 unfold result in HH;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HH];unfold raise;rewrite result_rename.
 eapply (prepend_point _ (up 2 M) (up 2 Q) (up 2 n) (up 2 u) (up 2 v) (up 2 c) (up 2 i) (up 2 a) (Var 1) (Var 0));[apply under;exact PHI|apply under;exact PHE|apply under;exact PHF|apply here].
Defined.

End ArithmeticNormalHistoryConstructors.
