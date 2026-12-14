(** Bounded EA induction constructs node counts throughout every actual
    accepted history. This does not assume or assert termination of a source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryRows.
Module ArithmeticNormalHistoryNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.
Import ArithmeticNormalHistoryNodeSyntax.ArithmeticNormalHistoryNodeSyntax.
Definition base_point G M C H b L l u i t
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry C H b Zero u))
 (HE:derives G (Eq (Add i Zero) l)) (HD:derives G (digitF L (width M) i t)) :
 derives G (entry C H b Zero t).
Proof.
 assert (EI:derives G (Eq i l)).
 { eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_zero|exact HE]. }
 eapply ArithmeticBoundedTermNodes.transport;[|exact HT].
 eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact DU|].
 eapply ArithmeticNormalHistoryTraversal.digit_index;[exact EI|exact HD].
Defined.
Definition base G M C H b L l u
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry C H b Zero u)) :
 derives G (at_time M C H b L l Zero).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ DU) as PD;
 unfold raise in PD;rewrite bounded_digit_rename,width_rename in PD.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HT) as PT;
 unfold raise in PT;rewrite entry_rename in PT.
 unfold at_time;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;apply imp_intro,imp_intro.
 eapply (base_point _ (up 2 M) (up 2 C) (up 2 H) (up 2 b) (up 2 L) (up 2 l) (up 2 u) (Var 1) (Var 0));
 [relax PD|relax PT|apply under,here|apply here].
Defined.
Definition next_index G i j l (HE:derives G (Eq (Add i (Succ j)) l)) :
 derives G (Eq (Add (Succ i) j) l).
Proof. eapply ArithmeticEquality.transitivity;[apply left_successor|].
 eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_successor|exact HE]. Defined.
Definition next_pair G B R N T M Q C H b n L l j i t x y
 (HM:derives G (models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b l)))
 (HL:derives G (Le l M)) (HA:derives G (at_time M C H b L l j))
 (HE:derives G (Eq (Add i (Succ j)) l)) (HD:derives G (digitF L (width M) i t))
 (HP:derives G (pair M Q n L i x y)) : derives G (entry C H b (Succ j) t).
Proof.
 pose proof (next_index G i j l HE) as EI.
 assert (BI:derives G (Le (Succ i) M)).
 { eapply transitive;[eapply right_equality;[exact EI|apply extend_right]|exact HL]. }
 pose proof (use_at G M C H b L l j (Succ i) x HA BI EI (and_left _ _ _ HP)) as HX.
 eapply ArithmeticBoundedTermNodes.transport.
 - eapply ArithmeticNormalHistoryTraversal.digit_unique;[eapply and_left;eapply and_right;exact HP|exact HD].
 - eapply (ArithmeticNormalNodeEnvelope.step G B R N T M Q C H b j l n x y).
   + exact HM.
   + eapply right_equality;[exact HE|apply extend_left].
   + eapply and_right;eapply and_right;exact HP.
   + exact HX.
Defined.
Definition next_point G B R N T M Q C H b n L l j i t
 (HM:derives G (models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b l)))
 (HL:derives G (Le l M)) (HR:derives G (rows M Q n L l))
 (HA:derives G (at_time M C H b L l j))
 (HE:derives G (Eq (Add i (Succ j)) l)) (HD:derives G (digitF L (width M) i t)) :
 derives G (entry C H b (Succ j) t).
Proof.
 assert (ROW:derives G (row M Q n L i)).
 { eapply ArithmeticNormalHistoryRows.use_rows;[exact HR|].
 eapply right_equality;[apply next_index;exact HE|apply extend_right]. }
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HM) as PM;unfold raise in PM;
 rewrite models_rename,ArithmeticQuadraticEnvelope.value_rename in PM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HL) as PL;unfold raise in PL;cbn [rename_formula] in PL.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HE) as PE;unfold raise in PE;cbn [rename_formula rename_term] in PE.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HD) as PD;unfold raise in PD;rewrite bounded_digit_rename,width_rename in PD.
 unfold row in ROW;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact ROW];unfold raise;rewrite entry_rename;cbn [rename_term].
 eapply (next_pair _ (up 2 B) (up 2 R) (up 2 N) (up 2 T) (up 2 M) (up 2 Q) (up 2 C) (up 2 H)
 (up 2 b) (up 2 n) (up 2 L) (up 2 l) (up 2 j) (up 2 i) (up 2 t) (Var 1) (Var 0));
 [relax PM|relax PL|relax PA|relax PE|relax PD|apply here].
Defined.
Definition advance G B R N T M Q C H b n L l j
 (HM:derives G (models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b l)))
 (HL:derives G (Le l M)) (HR:derives G (rows M Q n L l))
 (HA:derives G (at_time M C H b L l j)) : derives G (at_time M C H b L l (Succ j)).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HM) as PM;unfold raise in PM;
 rewrite models_rename,ArithmeticQuadraticEnvelope.value_rename in PM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HL) as PL;unfold raise in PL;cbn [rename_formula] in PL.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HR) as PR;unfold raise in PR;rewrite rows_rename in PR.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 unfold at_time;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;apply imp_intro,imp_intro.
 eapply (next_point _ (up 2 B) (up 2 R) (up 2 N) (up 2 T) (up 2 M) (up 2 Q) (up 2 C) (up 2 H)
 (up 2 b) (up 2 n) (up 2 L) (up 2 l) (up 2 j) (Var 1) (Var 0));
 [relax PM|relax PL|relax PR|relax PA|apply under,here|apply here].
Defined.
Definition all_times G B R N T M Q C H b n L l u
 (HM:derives G (models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b l)))
 (HL:derives G (Le l M)) (HR:derives G (rows M Q n L l))
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry C H b Zero u)) :
 derives G (All (property M C H b L l)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;eapply base;[exact DU|exact HT]|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename,ArithmeticQuadraticEnvelope.value_rename in PM.
 pose proof (renaming _ _ Datatypes.S HL) as PL;cbn [rename_formula] in PL.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite rows_rename in PR.
 apply all_intro,imp_intro;rewrite property_next.
 eapply (advance _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term M) (shift_term Q)
 (shift_term C) (shift_term H) (shift_term b) (shift_term n) (shift_term L) (shift_term l) (Var 0));
 [relax PM|relax PL|relax PR|apply here].
Defined.
Definition bounded G B R N T M Q C H b n L l u j i t
 (HM:derives G (models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b l)))
 (HL:derives G (Le l M)) (HR:derives G (rows M Q n L l))
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry C H b Zero u))
 (HE:derives G (Eq (Add i j) l)) (HD:derives G (digitF L (width M) i t)) :
 derives G (entry C H b j t).
Proof.
 pose proof (all_elim _ _ j (all_times G B R N T M Q C H b n L l u HM HL HR DU HT)) as HA;
 rewrite property_inst in HA.
 eapply use_at;[exact HA| |exact HE|exact HD].
 eapply transitive;[eapply right_equality;[exact HE|apply extend_right]|exact HL].
Defined.
Definition endpoint G B R N T M Q C H b n L l u c
 (HM:derives G (models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b l)))
 (HH:derives G (history M Q n u c l L)) (HT:derives G (entry C H b Zero u)) :
 derives G (entry C H b l c).
Proof. eapply (bounded G B R N T M Q C H b n L l u l Zero c);
 [exact HM|eapply length_bound;exact HH|eapply trace_rows;exact HH|eapply last;exact HH|exact HT|
 apply ArithmeticAdditionOrder.left_zero|eapply initial;exact HH]. Defined.
End ArithmeticNormalHistoryNodes.
Print Assumptions ArithmeticNormalHistoryNodes.bounded.
Print Assumptions ArithmeticNormalHistoryNodes.endpoint.
