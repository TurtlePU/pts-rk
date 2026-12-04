(** Preserve all old history rows when appending a term, then certify the new adjacent pair with its actual normal-step fact. Every row witness is bounded by the existing step certificate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalHistorySyntax ArithmeticNormalStepProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTableAppend ArithmeticWitnessAssignments.
Module ArithmeticNormalHistoryRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax.
Definition introduce_row G M Q n L k u v (DU:derives G (digitF L (width M) (Succ k) u)) (DV:derives G (digitF L (width M) k v)) (HF:derives G (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (row M Q n L k).
Proof.
 unfold row;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>v|_=>u end)).
 - intros [|[|i]] HI;try lia;apply reflects;first [exact (field_bound G Q (Succ M) Context [n;u;v] 2 HF)|exact (field_bound G Q (Succ M) Context [n;u;v] 1 HF)].
 - rewrite pair_subst,!assign_up;unfold pair;apply and_intro;[exact DU|apply and_intro;[exact DV|exact HF]].
Defined.
Definition use_rows G M Q n L l k (HR:derives G (rows M Q n L l)) (HI:derives G (Le (Succ k) l)) : derives G (row M Q n L k).
Proof. pose proof (use_row G _ l k HR HI) as H;unfold inst in H;rewrite row_subst,!instantiate_shift_term in H;exact H. Defined.
Definition preserve_pair G M Q n L l x k u v (HI:derives G (Le (Succ k) l)) (HP:derives G (pair M Q n L k u v)) : derives G (row M Q n (append M L l x) k).
Proof.
 eapply (introduce_row G M Q n (append M L l x) k u v).
 - apply ArithmeticTableAppend.old_digit;[apply successor_monotone;exact HI|eapply and_left;exact HP].
 - apply ArithmeticTableAppend.old_digit;[apply successor_right;exact HI|eapply and_left;eapply and_right;exact HP].
 - eapply and_right;eapply and_right;exact HP.
Defined.
Definition preserve_row G M Q n L l x k (HI:derives G (Le (Succ k) l)) (HR:derives G (row M Q n L k)) : derives G (row M Q n (append M L l x) k).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 unfold row in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR];unfold raise;rewrite row_rename,append_rename.
 eapply (preserve_pair _ (up 2 M) (up 2 Q) (up 2 n) (up 2 L) (up 2 l) (up 2 x) (up 2 k) (Var 1) (Var 0));[apply under;exact PI|apply here].
Defined.
Definition preserve_rows G M Q n L l x (HR:derives G (rows M Q n L l)) : derives G (rows M Q n (append M L l x) l).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite rows_rename in PR.
 unfold rows,before;apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?C _=>change (derives C (row (shift_term M) (shift_term Q) (shift_term n) (append (shift_term M) (shift_term L) (shift_term l) (shift_term x)) (Var 0))) end.
 eapply preserve_row;[apply here|eapply use_rows;[do 2 apply under;exact PR|apply here]].
Defined.
Definition extend_rows G M Q n L l u v (HR:derives G (rows M Q n L l)) (HT:derives G (Le (Succ L) (limit M l))) (HU:derives G (Le (Succ u) (Exp (width M)))) (DV:derives G (digitF L (width M) l v)) (HF:derives G (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (rows M Q n (append M L l u) (Succ l)).
Proof.
 apply ArithmeticPrefixRules.advance;[apply preserve_rows;exact HR|].
 unfold inst;rewrite row_subst,!instantiate_shift_term;cbn [subst_term replace_zero].
 eapply introduce_row;[apply ArithmeticTableAppend.append_digit;[exact HT|exact HU]|apply ArithmeticTableAppend.old_digit;[apply reflexive|exact DV]|exact HF].
Defined.

End ArithmeticNormalHistoryRows.
