(** Whole-history affine code bounds and actual scope certificates in one
    fixed original model, using the separately derived node-count invariant. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNormalHistoryNodes ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodeSyntax.
Module ArithmeticNormalHistoryCodes.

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
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep.
Import ArithmeticNormalHistoryCodeSyntax.ArithmeticNormalHistoryCodeSyntax.
Definition base_point G B R M K S e n L l u i t
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry B R K S e Zero n u))
 (HE:derives G (Eq (Add i Zero) l)) (HD:derives G (digitF L (width M) i t)) :
 derives G (entry B R K S e Zero n t).
Proof.
 assert (EI:derives G (Eq i l)).
 { eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_zero|exact HE]. }
 eapply entry_transport;[|exact HT].
 eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact DU|].
 eapply ArithmeticNormalHistoryTraversal.digit_index;[exact EI|exact HD].
Defined.
Definition base G B R M K S e n L l u
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry B R K S e Zero n u)) :
 derives G (at_time B R M K S e n L l Zero).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ DU) as PD;
 unfold raise in PD;rewrite bounded_digit_rename,width_rename in PD.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HT) as PT;
 unfold raise in PT;rewrite entry_rename in PT.
 unfold at_time;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;apply imp_intro,imp_intro.
 eapply (base_point _ (up 2 B) (up 2 R) (up 2 M) (up 2 K) (up 2 S) (up 2 e) (up 2 n) (up 2 L) (up 2 l) (up 2 u) (Var 1) (Var 0));
 [relax PD|relax PT|apply under,here|apply here].
Defined.
Definition next_pair G B R N T M Q C H K S b e n L l j i t x y
 (HM:derives G (models B R N T M Q C H K S (value K S e l)))
 (HL:derives G (Le l M))
 (HN:derives G (Le (Add n S) K))
 (HC:derives G (counts M C H b L l))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b l) S))
 (HA:derives G (at_time B R M K S e n L l j))
 (HE:derives G (Eq (Add i (Succ j)) l)) (HD:derives G (digitF L (width M) i t))
 (HP:derives G (pair M Q n L i x y)) : derives G (entry B R K S e (Succ j) n t).
Proof.
 pose proof (ArithmeticNormalHistoryNodes.next_index G i j l HE) as EI.
 assert (BI:derives G (Le (Succ i) M)).
 { eapply transitive;[eapply right_equality;[exact EI|apply extend_right]|exact HL]. }
 pose proof (use_at G B R M K S e n L l j (Succ i) x HA BI EI (and_left _ _ _ HP)) as HX.
 pose proof (count_at G M C H b L l S j (Succ i) x HC HB BI EI (and_left _ _ _ HP)) as NX.
 eapply entry_transport.
 - eapply ArithmeticNormalHistoryTraversal.digit_unique;[eapply and_left;eapply and_right;exact HP|exact HD].
 - eapply (ArithmeticUniformNormalCodeStep.step G B R N T M Q C H K S e j l n x y).
   + exact HM.
   + eapply right_equality;[exact HE|apply extend_left].
   + exact HN.
   + exact NX.
   + eapply and_right;eapply and_right;exact HP.
   + exact HX.
Defined.
Definition next_point G B R N T M Q C H K S b e n L l j i t
 (HM:derives G (models B R N T M Q C H K S (value K S e l)))
 (HL:derives G (Le l M))
 (HR:derives G (rows M Q n L l))
 (HN:derives G (Le (Add n S) K))
 (HC:derives G (counts M C H b L l))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b l) S))
 (HA:derives G (at_time B R M K S e n L l j))
 (HE:derives G (Eq (Add i (Succ j)) l))
 (HD:derives G (digitF L (width M) i t))
 : derives G (entry B R K S e (Succ j) n t).
Proof.
 assert (ROW:derives G (row M Q n L i)).
 { eapply ArithmeticNormalHistoryRows.use_rows;[exact HR|].
 eapply right_equality;[apply ArithmeticNormalHistoryNodes.next_index;exact HE|apply extend_right]. }
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename,value_rename in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HL) as PHL;unfold raise in PHL;cbn [rename_formula rename_term] in PHL.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HN) as PHN;unfold raise in PHN;cbn [rename_formula rename_term] in PHN.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HC) as PHC;unfold raise in PHC;rewrite counts_rename in PHC.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula rename_term] in PHB;rewrite ArithmeticQuadraticEnvelope.value_rename in PHB.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HA) as PHA;unfold raise in PHA;rewrite at_rename in PHA.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula rename_term] in PHE.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (M) G _ HD) as PHD;unfold raise in PHD;rewrite bounded_digit_rename,width_rename in PHD.
 unfold row in ROW;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact ROW];unfold raise;rewrite entry_rename;cbn [rename_term].
 eapply (next_pair _ (up 2 B) (up 2 R) (up 2 N) (up 2 T) (up 2 M) (up 2 Q) (up 2 C) (up 2 H) (up 2 K) (up 2 S) (up 2 b) (up 2 e) (up 2 n) (up 2 L) (up 2 l) (up 2 j) (up 2 i) (up 2 t) (Var 1) (Var 0));
 [relax PHM|relax PHL|relax PHN|relax PHC|relax PHB|relax PHA|relax PHE|relax PHD|apply here].
Defined.
Definition advance G B R N T M Q C H K S b e n L l j
 (HM:derives G (models B R N T M Q C H K S (value K S e l)))
 (HL:derives G (Le l M))
 (HR:derives G (rows M Q n L l))
 (HN:derives G (Le (Add n S) K))
 (HC:derives G (counts M C H b L l))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b l) S))
 (HA:derives G (at_time B R M K S e n L l j))
 : derives G (at_time B R M K S e n L l (Succ j)).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename,value_rename in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HL) as PHL;unfold raise in PHL;cbn [rename_formula rename_term] in PHL.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HR) as PHR;unfold raise in PHR;rewrite rows_rename in PHR.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HN) as PHN;unfold raise in PHN;cbn [rename_formula rename_term] in PHN.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HC) as PHC;unfold raise in PHC;rewrite counts_rename in PHC.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula rename_term] in PHB;rewrite ArithmeticQuadraticEnvelope.value_rename in PHB.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (domain M) G _ HA) as PHA;unfold raise in PHA;rewrite at_rename in PHA.
 unfold at_time;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;apply imp_intro,imp_intro.
 eapply (next_point _ (up 2 B) (up 2 R) (up 2 N) (up 2 T) (up 2 M) (up 2 Q) (up 2 C) (up 2 H) (up 2 K) (up 2 S) (up 2 b) (up 2 e) (up 2 n) (up 2 L) (up 2 l) (up 2 j) (Var 1) (Var 0));
 [relax PHM|relax PHL|relax PHR|relax PHN|relax PHC|relax PHB|relax PHA|apply under,here|apply here].
Defined.
Definition all_times G B R N T M Q C H K S b e n L l u
 (HM:derives G (models B R N T M Q C H K S (value K S e l)))
 (HL:derives G (Le l M))
 (HR:derives G (rows M Q n L l))
 (HN:derives G (Le (Add n S) K))
 (HC:derives G (counts M C H b L l))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b l) S))
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry B R K S e Zero n u)) :
 derives G (All (property B R M K S e n L l)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;eapply base;[exact DU|exact HT]|].
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename,value_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;cbn [rename_formula rename_term] in PHL.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite rows_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;cbn [rename_formula rename_term] in PHN.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite counts_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula rename_term] in PHB;rewrite ArithmeticQuadraticEnvelope.value_rename in PHB.
 apply all_intro,imp_intro;rewrite property_next.
 eapply (advance _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term M) (shift_term Q) (shift_term C) (shift_term H) (shift_term K) (shift_term S) (shift_term b) (shift_term e) (shift_term n) (shift_term L) (shift_term l) (Var 0));
 [relax PHM|relax PHL|relax PHR|relax PHN|relax PHC|relax PHB|apply here].
Defined.
Definition bounded G B R N T M Q C H K S b e n L l u j i t
 (HM:derives G (models B R N T M Q C H K S (value K S e l)))
 (HL:derives G (Le l M))
 (HR:derives G (rows M Q n L l))
 (HN:derives G (Le (Add n S) K))
 (HC:derives G (counts M C H b L l))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b l) S))
 (DU:derives G (digitF L (width M) l u)) (HT:derives G (entry B R K S e Zero n u))
 (HE:derives G (Eq (Add i j) l)) (HD:derives G (digitF L (width M) i t)) :
 derives G (entry B R K S e j n t).
Proof.
 pose proof (all_elim _ _ j (all_times G B R N T M Q C H K S b e n L l u HM HL HR HN HC HB DU HT)) as HA;
 rewrite property_inst in HA.
 eapply use_at;[exact HA| |exact HE|exact HD].
 eapply transitive;[eapply right_equality;[exact HE|apply extend_right]|exact HL].
Defined.
Definition endpoint G B R N T M Q C H K S b e n L l u c
 (HM:derives G (models B R N T M Q C H K S (value K S e l)))
 (MN:derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b l)))
 (HN:derives G (Le (Add n S) K)) (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b l) S))
 (HH:derives G (history M Q n u c l L))
 (HT:derives G (ArithmeticNormalNodeEnvelope.entry C H b Zero u))
 (HE:derives G (entry B R K S e Zero n u)) : derives G (entry B R K S e l n c).
Proof.
 eapply (bounded G B R N T M Q C H K S b e n L l u l Zero c).
 - exact HM.
 - eapply length_bound;exact HH.
 - eapply trace_rows;exact HH.
 - exact HN.
 - eapply ArithmeticNormalHistoryNodes.all_times;
 [exact MN|eapply length_bound;exact HH|eapply trace_rows;exact HH|eapply last;exact HH|exact HT].
 - exact HB.
 - eapply last;exact HH.
 - exact HE.
 - apply ArithmeticAdditionOrder.left_zero.
 - eapply initial;exact HH.
Defined.
End ArithmeticNormalHistoryCodes.
Print Assumptions ArithmeticNormalHistoryCodes.bounded.
Print Assumptions ArithmeticNormalHistoryCodes.endpoint.
