(** Generic fixed-height allocation from an actual supplied tower segment. The height is a finite syntactic parameter; every new digit and its capacity are derived internally, without assuming arbitrary-height tower totality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFiniteSetActions ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticAdditionAssociativity ArithmeticExponentLaws.
Module ArithmeticFixedTowerReserve.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Section FixedHeight.
Variable depth:nat.
Definition jump k:=ArithmeticTowerFixedIteration.advance depth k.
Definition room k i:=Add k (Mul (numeral depth) i).
Lemma jump_rename k f : rename_term f (jump k)=jump (rename_term f k).
Proof. unfold jump,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ?ArithmeticTowerFixedIteration.advance_rename,?numeral_rename;reflexivity. Qed.
Lemma jump_subst k f : subst_term f (jump k)=jump (subst_term f k).
Proof. unfold jump,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ?ArithmeticTowerFixedIteration.advance_subst,?numeral_subst;reflexivity. Qed.
Lemma room_rename k i f : rename_term f (room k i)=room (rename_term f k) (rename_term f i).
Proof. unfold room,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ?ArithmeticTowerFixedIteration.advance_rename,?numeral_rename;reflexivity. Qed.
Lemma room_subst k i f : subst_term f (room k i)=room (subst_term f k) (subst_term f i).
Proof. unfold room,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ?ArithmeticTowerFixedIteration.advance_subst,?numeral_subst;reflexivity. Qed.
Definition reservoir h (M:term) b T B k r i:=And (digitF T b k r) (And (Le B r) (Le (room k i) h)).
Lemma reservoir_rename h M b T B k r i f : rename_formula f (reservoir h M b T B k r i)=reservoir (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f B) (rename_term f k) (rename_term f r) (rename_term f i).
Proof. unfold reservoir;cbn [rename_formula];rewrite bounded_digit_rename,room_rename;reflexivity. Qed.
Lemma reservoir_subst h M b T B k r i f : subst_formula f (reservoir h M b T B k r i)=reservoir (subst_term f h) (subst_term f M) (subst_term f b) (subst_term f T) (subst_term f B) (subst_term f k) (subst_term f r) (subst_term f i).
Proof. unfold reservoir;cbn [subst_formula];rewrite bounded_digit_subst,room_subst;reflexivity. Qed.
Lemma reservoir_bounded h M b T B k r i : bounded (reservoir h M b T B k r i).
Proof. unfold reservoir;apply bounded_and;[apply digit_bounded|repeat constructor]. Qed.
Definition room_step G k i a (HE:derives G (Eq i (Succ a))) : derives G (Eq (room (jump k) a) (room k i)).
Proof.
 unfold room,jump;eapply transitivity;[apply addition_left,ArithmeticTowerFixedIteration.advance_add|].
 eapply transitivity;[apply ArithmeticMultiplicationLaws.permute|].
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 apply addition_right;eapply transitivity;[apply symmetry;apply arithmetic,multiplication_successor|apply multiplication_right,symmetry;exact HE].
Defined.
Definition room_next G k i a h (HE:derives G (Eq i (Succ a))) (HR:derives G (Le (room k i) h)) : derives G (Le (room (jump k) a) h).
Proof. eapply left_equality;[apply symmetry;exact (room_step G k i a HE)|exact HR]. Defined.
Definition current_index G k i h (HR:derives G (Le (room k i) h)) : derives G (Le k h).
Proof. eapply transitive;[apply extend_right|exact HR]. Defined.
Definition next_index G k i a h (HE:derives G (Eq i (Succ a))) (HR:derives G (Le (room k i) h)) : derives G (Le (jump k) h).
Proof. eapply current_index;exact (room_next G k i a h HE HR). Defined.
Definition value_bound G h M b T k r (HS:derives G (segment h M b T)) (HK:derives G (Le k h)) (HD:derives G (digitF T b k r)) : derives G (Le r M).
Proof. eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[exact HS|exact HK]|exact HD]. Defined.
Definition source_bound G h M b T B k r i (HS:derives G (segment h M b T)) (HR:derives G (reservoir h M b T B k r i)) : derives G (Le B M).
Proof. eapply transitive;[eapply and_left;eapply and_right;exact HR|eapply value_bound;[exact HS|eapply current_index;eapply and_right;eapply and_right;exact HR|eapply and_left;exact HR]]. Defined.
Definition next_bound G h M b T B k r v (HS:derives G (segment h M b T)) (HK:derives G (Le (jump k) h)) (DR:derives G (digitF T b k r)) (DV:derives G (digitF T b (jump k) v)) (HB:derives G (Le B r)) : derives G (Le (ArithmeticTermTowerBounds.iterate depth B) v).
Proof. eapply right_equality;[apply symmetry;exact (ArithmeticTowerFixedIteration.repeated depth G h M b T k v r HS HK DV DR)|apply ArithmeticTermTowerBounds.monotone;exact HB]. Defined.
Definition next h M b T B k a v:=reservoir h M b T (ArithmeticTermTowerBounds.iterate depth B) (jump k) v a.
Lemma next_rename h M b T B k a v f : rename_formula f (next h M b T B k a v)=next (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f B) (rename_term f k) (rename_term f a) (rename_term f v).
Proof. unfold next;rewrite reservoir_rename,ArithmeticTermTowerBounds.iterate_rename,jump_rename;reflexivity. Qed.
Lemma next_subst h M b T B k a v f : subst_formula f (next h M b T B k a v)=next (subst_term f h) (subst_term f M) (subst_term f b) (subst_term f T) (subst_term f B) (subst_term f k) (subst_term f a) (subst_term f v).
Proof. unfold next;rewrite reservoir_subst,ArithmeticTermTowerBounds.iterate_subst,jump_subst;reflexivity. Qed.
Definition next_value G h M b T B k r i a v (HS:derives G (segment h M b T)) (HR:derives G (reservoir h M b T B k r i)) (HE:derives G (Eq i (Succ a))) (DV:derives G (digitF T b (jump k) v)) : derives G (next h M b T B k a v).
Proof. pose proof (and_right _ _ _ (and_right _ _ _ HR)) as HC.
 unfold next,reservoir;apply and_intro;[exact DV|apply and_intro;[exact (next_bound G h M b T B k r v HS (next_index G k i a h HE HC) (and_left _ _ _ HR) DV (and_left _ _ _ (and_right _ _ _ HR)))|exact (room_next G k i a h HE HC)]]. Defined.
Definition allocate G h M b T B k r i a (HS:derives G (segment h M b T)) (HR:derives G (reservoir h M b T B k r i)) (HE:derives G (Eq i (Succ a))) : derives G (BEx M (next (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term B) (shift_term k) (shift_term a) (Var 0))).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite reservoir_rename in PHR;cbn [rename_formula rename_term] in PHR.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term] in PHE.
 pose proof (ArithmeticTowerRowSyntax.node_digits G T b M (jump k) (ArithmeticTowerRowSyntax.segment_node G h M b T (jump k) HS (next_index G k i a h HE (and_right _ _ _ (and_right _ _ _ HR))))) as EX;unfold shift_term in EX;rewrite jump_rename in EX.
 eapply ex_elim;[exact EX|];apply (ex_intro _ _ (Var 0));unfold inst,shift_formula;cbn [rename_formula subst_formula rename_term subst_term replace_zero];rewrite next_rename,next_subst;cbn [rename_term subst_term replace_zero];rewrite !rename_shift,!instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|].
 eapply (next_value _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term B) (shift_term k) (shift_term r) (shift_term i) (shift_term a) (Var 0));[apply under;exact PHS|apply under;exact PHR|apply under;exact PHE|eapply and_right;apply here].
Defined.
Definition lower G h M b T B E k r i (HB:derives G (Le E B)) (HR:derives G (reservoir h M b T B k r i)) : derives G (reservoir h M b T E k r i).
Proof. apply and_intro;[eapply and_left;exact HR|apply and_intro;[eapply transitive;[exact HB|eapply and_left;eapply and_right;exact HR]|eapply and_right;eapply and_right;exact HR]]. Defined.
End FixedHeight.

End ArithmeticFixedTowerReserve.
