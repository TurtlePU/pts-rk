(** All original raw-substitution leaves. EA constructs the decremented numeral; original Code guards follow from scope serialization. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier ArithmeticSubstitutionConstructors ArithmeticNumeralDeductions ArithmeticPairDeductions ArithmeticOrderDifference.
Module ArithmeticRawSubstitutionLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier.ArithmeticRawSubstitutionCarrier.
Definition leaf_tag (variable:bool):=ArithmeticSubstitutionConstructors.leaf_tag variable.
Definition copy G (variable:bool) P n k d v a i (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (unary (leaf_tag variable) a))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HN:derives G (fact (source_table P) (Succ (source_bound P)) Natural [a;i]))
 (HG:derives G (ArithmeticSubstitutionConstructors.condition variable k i)) : derives G (certificate P n k v (unary (leaf_tag variable) a)).
Proof.
 assert (HE:derives G (envelope (power P n (unary (leaf_tag variable) a)) (unary (leaf_tag variable) a))) by apply ArithmeticRawSubstitutionBounds.input_envelope.
 eapply introduce;[exact HE|].
 eapply (ArithmeticSubstitutionConstructors.copy _ variable);[exact (target_model G P HM)|exact (replacement_code G P n v HM HV)|exact (original_fact G P Natural [a;i] HM HN)|exact HG|].
 exact (head_bound G P n k d v _ _ HM HK HS HR HE). Defined.
Definition selected G P n k d v a (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (unary TVar a))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HN:derives G (fact (source_table P) (Succ (source_bound P)) Natural [a;k])) : derives G (certificate P n k v (unary TVar a)).
Proof.
 assert (HE:derives G (envelope (power P n (unary TVar a)) v)) by (apply ArithmeticRawSubstitutionBounds.replacement_envelope;exact (replacement_bound G P d v HR)).
 eapply introduce;[exact HE|].
 eapply ArithmeticSubstitutionConstructors.selected;[exact (target_model G P HM)|exact (replacement_code G P n v HM HV)|exact (original_fact G P Natural [a;k] HM HN)|].
 exact (head_bound G P n k d v _ _ HM HK HS HR HE). Defined.
Definition above_value G P n k d v a i b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (unary TVar a))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HN:derives G (fact (source_table P) (Succ (source_bound P)) Natural [a;Succ i])) (HI:derives G (Le (Succ i) n)) (HG:derives G (Le k i))
 (HE:derives G (envelope (ambient i) b)) (HB:derives G (fact (target_table P) (Succ (target_bound P)) Natural [b;i])) : derives G (certificate P n k v (unary TVar a)).
Proof.
 assert (HU:derives G (envelope (power P n (unary TVar a)) (unary TVar b))).
 { eapply enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply extend_left|apply reflexive]|].
   eapply ArithmeticShiftEnvelopes.leaf_envelope;[exact HI| |].
   - eapply transitive;[|apply ArithmeticPairDeductions.tag_bound]. exact (ArithmeticNumeralDeductions.order 32 1 ltac:(lia) G).
   - eapply enlarge;[apply ArithmeticNumericSlack.ambient_monotone,successor_right,reflexive|exact HE]. }
 eapply introduce;[exact HU|].
 eapply ArithmeticSubstitutionConstructors.above;[exact (target_model G P HM)|exact (replacement_code G P n v HM HV)|exact (original_fact G P Natural [a;Succ i] HM HN)|exact HB|exact HG|].
 exact (head_bound G P n k d v _ _ HM HK HS HR HU). Defined.
Definition above G P n k d v a i (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (unary TVar a))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HN:derives G (fact (source_table P) (Succ (source_bound P)) Natural [a;Succ i])) (HI:derives G (Le (Succ i) n)) (HG:derives G (Le k i)) : derives G (certificate P n k v (unary TVar a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite source_rename,unary_rename in PS.
 pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite scoped_rename in PV.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite renamed_rename in PR.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite fact_rename in PN;cbn [map] in PN.
 pose proof (renaming _ _ Datatypes.S HI) as PI.
 pose proof (renaming _ _ Datatypes.S HG) as PG.
 eapply ex_elim;[apply ArithmeticNaturalTotality.natural_total;[exact (target_model G P HM)|]|].
 - eapply numeric_capacity;[exact HM|exact HS|]. eapply transitive;[apply forget_successor;exact HI|apply successor_right,reflexive].
 - unfold shift_formula;rewrite certificate_rename,unary_rename.
   eapply above_value;[relax PM|relax PK|relax PS|relax PV|relax PR|relax PN|relax PI|relax PG|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition above_index G P n k d v a i j (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (unary TVar a))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HN:derives G (fact (source_table P) (Succ (source_bound P)) Natural [a;i])) (HI:derives G (Le i n)) (HG:derives G (Le (Succ k) i)) (E:derives G (Eq i (Succ j))) : derives G (certificate P n k v (unary TVar a)).
Proof.
 eapply above;[exact HM|exact HK|exact HS|exact HV|exact HR| | |].
 - eapply ArithmeticFactTransport.transport;[|exact HN]. split;[apply eq_reflexivity|split;[exact E|exact tt]].
 - eapply left_equality;[exact E|exact HI].
 - apply reflects;eapply right_equality;[exact E|exact HG]. Defined.
Definition strict G P n k d v a i (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (unary TVar a))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HN:derives G (fact (source_table P) (Succ (source_bound P)) Natural [a;i])) (HI:derives G (Le i n)) (HG:derives G (Le (Succ k) i)) : derives G (certificate P n k v (unary TVar a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite source_rename,unary_rename in PS.
 pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite scoped_rename in PV.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite renamed_rename in PR.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite fact_rename in PN;cbn [map] in PN.
 pose proof (renaming _ _ Datatypes.S HI) as PI.
 pose proof (renaming _ _ Datatypes.S HG) as PG.
 eapply ex_elim;[apply ArithmeticOrderDifference.total;eapply transitive;[apply successor_monotone,ArithmeticOrderDeductions.zero|exact HG]|].
 unfold shift_formula;rewrite certificate_rename,unary_rename.
 eapply above_index;[relax PM|relax PK|relax PS|relax PV|relax PR|relax PN|relax PI|relax PG|].
 eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|].
 eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero]. Defined.
Definition variable G P n k d v a i (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n (unary TVar a))) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v))
 (HN:derives G (fact (source_table P) (Succ (source_bound P)) Natural [a;i])) (HI:derives G (Le (Succ i) (Succ n))) : derives G (certificate P n k v (unary TVar a)).
Proof.
 eapply or_elim;[apply (compare G k i)| |].
 - eapply or_elim;[apply discrete,here| |].
   + eapply selected;[relax HM|relax HK|relax HS|relax HV|relax HR|].
     eapply ArithmeticFactTransport.transport;[|relax HN]. split;[apply eq_reflexivity|split;[apply symmetry,here|exact tt]].
   + eapply strict;[relax HM|relax HK|relax HS|relax HV|relax HR|relax HN|apply reflects;relax HI|apply here].
 - eapply (copy _ true);[relax HM|relax HK|relax HS|relax HV|relax HR|relax HN|apply here]. Defined.

End ArithmeticRawSubstitutionLeaves.
