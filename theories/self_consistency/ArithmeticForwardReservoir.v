(** Allocate the complete transition storage from an actual supplied tower row. Exact count decrease preserves the remaining-height inequality. Every digit is recovered from the literal tower segment; arbitrary-height tower totality is never assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticTreeCodes ArithmeticForwardTransitionBounds ArithmeticTermTowerBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFiniteSetActions ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticAdditionAssociativity ArithmeticExponentLaws.
Module ArithmeticForwardReservoir.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Definition jump k:=ArithmeticTowerFixedIteration.advance ArithmeticForwardTransitionBounds.fixed_height k.
Definition room k i:=Add k (Mul (numeral ArithmeticForwardTransitionBounds.fixed_height) i).
Definition pool M:=Add M (ArithmeticFiniteSetActions.capacity (Succ M)).
Lemma jump_rename k f : rename_term f (jump k)=jump (rename_term f k).
Proof. unfold jump,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ?ArithmeticTowerFixedIteration.advance_rename,?numeral_rename;reflexivity. Qed.
Lemma jump_subst k f : subst_term f (jump k)=jump (subst_term f k).
Proof. unfold jump,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ?ArithmeticTowerFixedIteration.advance_subst,?numeral_subst;reflexivity. Qed.
Lemma room_rename k i f : rename_term f (room k i)=room (rename_term f k) (rename_term f i).
Proof. unfold room,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ?ArithmeticTowerFixedIteration.advance_rename,?numeral_rename;reflexivity. Qed.
Lemma room_subst k i f : subst_term f (room k i)=room (subst_term f k) (subst_term f i).
Proof. unfold room,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ?ArithmeticTowerFixedIteration.advance_subst,?numeral_subst;reflexivity. Qed.
Lemma pool_rename M f : rename_term f (pool M)=pool (rename_term f M).
Proof. unfold pool,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ?ArithmeticTowerFixedIteration.advance_rename,?numeral_rename;reflexivity. Qed.
Lemma pool_subst M f : subst_term f (pool M)=pool (subst_term f M).
Proof. unfold pool,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ?ArithmeticTowerFixedIteration.advance_subst,?numeral_subst;reflexivity. Qed.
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
Definition storage_bound G h M b T B k r v (HS:derives G (segment h M b T)) (HK:derives G (Le (jump k) h)) (DR:derives G (digitF T b k r)) (DV:derives G (digitF T b (jump k) v)) (HB:derives G (Le B r)) : derives G (Le (ArithmeticForwardTransitionBounds.storage B) v).
Proof.
 eapply right_equality;[apply symmetry;exact (ArithmeticTowerFixedIteration.repeated ArithmeticForwardTransitionBounds.fixed_height G h M b T k v r HS HK DV DR)|].
 eapply transitive;[apply ArithmeticForwardTransitionBounds.storage_tower|apply ArithmeticTermTowerBounds.monotone;exact HB].
Defined.
Definition allocated h M b T B k a v:=And (reservoir h M b T (ArithmeticForwardTransitionBounds.target B) (jump k) v a) (Le (ArithmeticForwardTransitionBounds.storage B) v).
Lemma allocated_rename h M b T B k a v f : rename_formula f (allocated h M b T B k a v)=allocated (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f B) (rename_term f k) (rename_term f a) (rename_term f v).
Proof. unfold allocated;cbn [rename_formula];rewrite reservoir_rename,ArithmeticForwardTransitionBounds.target_rename,jump_rename,ArithmeticForwardTransitionBounds.storage_rename;reflexivity. Qed.
Lemma allocated_subst h M b T B k a v f : subst_formula f (allocated h M b T B k a v)=allocated (subst_term f h) (subst_term f M) (subst_term f b) (subst_term f T) (subst_term f B) (subst_term f k) (subst_term f a) (subst_term f v).
Proof. unfold allocated;cbn [subst_formula];rewrite reservoir_subst,ArithmeticForwardTransitionBounds.target_subst,jump_subst,ArithmeticForwardTransitionBounds.storage_subst;reflexivity. Qed.
Lemma allocated_bounded h M b T B k a v : bounded (allocated h M b T B k a v).
Proof. apply bounded_and;[apply reservoir_bounded|constructor]. Qed.
Definition allocate_value G h M b T B k r i a v (HS:derives G (segment h M b T)) (HR:derives G (reservoir h M b T B k r i)) (HE:derives G (Eq i (Succ a))) (DV:derives G (digitF T b (jump k) v)) : derives G (allocated h M b T B k a v).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ HR)) as HC.
 pose proof (storage_bound G h M b T B k r v HS (next_index G k i a h HE HC) (and_left _ _ _ HR) DV (and_left _ _ _ (and_right _ _ _ HR))) as HB.
 unfold allocated,reservoir;apply and_intro;[apply and_intro;[exact DV|apply and_intro;[eapply transitive;[apply extend_right|exact HB]|exact (room_next G k i a h HE HC)]]|exact HB].
Defined.
Definition allocate G h M b T B k r i a (HS:derives G (segment h M b T)) (HR:derives G (reservoir h M b T B k r i)) (HE:derives G (Eq i (Succ a))) : derives G (BEx M (allocated (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term B) (shift_term k) (shift_term a) (Var 0))).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite reservoir_rename in PHR;cbn [rename_formula rename_term] in PHR.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term] in PHE.
 pose proof (ArithmeticTowerRowSyntax.node_digits G T b M (jump k) (ArithmeticTowerRowSyntax.segment_node G h M b T (jump k) HS (next_index G k i a h HE (and_right _ _ _ (and_right _ _ _ HR))))) as EX;unfold shift_term in EX;rewrite jump_rename in EX.
 eapply ex_elim;[exact EX|];apply (ex_intro _ _ (Var 0));unfold inst,shift_formula;cbn [rename_formula subst_formula rename_term subst_term replace_zero];rewrite allocated_rename,allocated_subst;cbn [rename_term subst_term replace_zero];rewrite !rename_shift,!instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|].
 eapply (allocate_value _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term B) (shift_term k) (shift_term r) (shift_term i) (shift_term a) (Var 0));[apply under;exact PHS|apply under;exact PHR|apply under;exact PHE|eapply and_right;apply here].
Defined.
Definition into_pool G M x (HX:derives G (Le x M)) : derives G (Le x (pool M)).
Proof. eapply transitive;[exact HX|apply extend_right]. Defined.
Definition capacity_pool G B M (HB:derives G (Le B M)) : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ B)) (pool M)).
Proof. eapply transitive;[unfold ArithmeticFiniteSetActions.capacity;apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;exact HB|apply extend_left]. Defined.

End ArithmeticForwardReservoir.
