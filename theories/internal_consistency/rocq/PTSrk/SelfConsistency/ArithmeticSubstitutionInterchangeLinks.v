(** Construct the next original binder replacement link and return it to the SAME compact model. Lower insertion and proved compaction discharge recursive carrier growth; all child scopes come from original source Shift facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionCompaction ArithmeticSubstitutionLower ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticShiftTotality.
Module ArithmeticSubstitutionInterchangeLinks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax.ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier.ArithmeticSubstitutionInterchangeCarrier.
Definition input_successor G P n a b (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (source_bound P)))
 (HA:derives G (scoped P n a)) (HF:derives G (fact (source_table P) (Succ (source_bound P)) Shift [Zero;a;b])) : derives G (scoped P (Succ n) b).
Proof. exact (ArithmeticScopeCarrier.lift_scope G (source_bound P) (input_bound P) (source_table P) (input_table P) n Zero a b (input_capacity G P HM) (source_model G P HM) (input_model G P HM) HN HA HF). Defined.
Definition lift_original_shift G P k a b (HM:derives G (conditions P)) (HF:derives G (fact (source_table P) (Succ (source_bound P)) Shift [k;a;b])) : derives G (shifted P k a b).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Shift [k;a;b] (source_to_lift G P HM) (source_model G P HM) (lift_model G P HM) HF). Defined.
Definition compact_lower G P n k v u w u1 v1 w1 (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HU:derives G (scoped P (Succ n) u)) (HV:derives G (scoped P n v)) (HW:derives G (link P k v u w))
 (HU1:derives G (scoped P (Succ (Succ n)) u1)) (HV1:derives G (scoped P (Succ n) v1))
 (Hus:derives G (fact (source_table P) (Succ (source_bound P)) Shift [Zero;u;u1]))
 (Hvs:derives G (fact (source_table P) (Succ (source_bound P)) Shift [Zero;v;v1]))
 (Hws:derives G (shifted P Zero w w1)) : derives G (link P (Succ k) v1 u1 w1).
Proof.
 assert (HL:derives G (output P (Succ k) v1 u1 w1)).
 { eapply ArithmeticSubstitutionLower.substitute_transport;
   [exact (compact_model G P HM)|exact (lift_scope_model G P HM)|exact (lift_model G P HM)|exact (output_model G P HM)|exact (lift_scope_capacity G P HM)|exact (lift_capacity G P HM)|exact (output_capacity G P HM)|apply ArithmeticOrderDeductions.zero|exact HK| | |exact (lift_original_shift G P Zero v v1 HM Hvs)|exact HW|exact Hws|exact (lift_original_shift G P Zero u u1 HM Hus)].
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [Succ n;u] (input_to_compact G P HM) (input_model G P HM) (compact_model G P HM) HU).
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [n;v] (input_to_scope G P HM) (input_model G P HM) (lift_scope_model G P HM) HV). }
 pose proof (ArithmeticRawSubstitutionCompaction.compact G (ArithmeticRawSubstitutionStatic.specialize (compact_setup P) (Succ n) v1) (output_bound P) (output_table P) (Succ k) u1 w1
 (ArithmeticRawSubstitutionStatic.ready G (compact_setup P) (Succ n) v1 (compact_static G P HM) HV1) (output_model G P HM) (successor_monotone G k n HK) HU1 HL) as HC.
 exact (and_right _ _ _ HC). Defined.
Definition next_link P k w u1 v1:=BEx (lift_bound P)
 (And (shifted (rename_parameters Datatypes.S P) Zero (shift_term w) (Var 0))
 (link (rename_parameters Datatypes.S P) (Succ (shift_term k)) (shift_term v1) (shift_term u1) (Var 0))).
Lemma next_link_rename P k w u1 v1 f : rename_formula f (next_link P k w u1 v1)=next_link (rename_parameters f P) (rename_term f k) (rename_term f w) (rename_term f u1) (rename_term f v1).
Proof. unfold next_link,BEx;cbn [rename_formula rename_term];rewrite shifted_rename,link_rename,!parameters_shift;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Definition next_value G P n k v u w u1 v1 w1 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HN:derives G (Le (Succ (Succ n)) (source_bound P)))
 (HU:derives G (scoped P (Succ n) u)) (HV:derives G (scoped P n v)) (HW:derives G (link P k v u w))
 (Hus:derives G (fact (source_table P) (Succ (source_bound P)) Shift [Zero;u;u1]))
 (Hvs:derives G (fact (source_table P) (Succ (source_bound P)) Shift [Zero;v;v1]))
 (Hws:derives G (shifted P Zero w w1)) : derives G (next_link P k w u1 v1).
Proof.
 pose proof (input_successor G P (Succ n) u u1 HM HN HU Hus) as HU1.
 pose proof (input_successor G P n v v1 HM (forget_successor G (Succ n) _ HN) HV Hvs) as HV1.
 pose proof (compact_lower G P n k v u w u1 v1 w1 HM HK HU HV HW HU1 HV1 Hus Hvs Hws) as Hnew.
 apply (ex_intro _ _ w1);cbn [inst subst_formula subst_term replace_zero];rewrite shifted_subst,link_subst,!parameters_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[apply reflects;exact (field_bound G (lift_table P) (Succ (lift_bound P)) Shift [Zero;w;w1] 2 Hws)|apply and_intro;assumption]. Defined.
Definition construct_next G P n k v u w u1 v1 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HN:derives G (Le (Succ (Succ n)) (source_bound P)))
 (HU:derives G (scoped P (Succ n) u)) (HV:derives G (scoped P n v)) (HW:derives G (link P k v u w))
 (Hus:derives G (fact (source_table P) (Succ (source_bound P)) Shift [Zero;u;u1]))
 (Hvs:derives G (fact (source_table P) (Succ (source_bound P)) Shift [Zero;v;v1])) : derives G (next_link P k w u1 v1).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HN) as PN.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite scoped_rename in PU.
 pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite scoped_rename in PV.
 pose proof (renaming _ _ Datatypes.S HW) as PW;rewrite link_rename in PW.
 pose proof (renaming _ _ Datatypes.S Hus) as Pus;rewrite fact_rename in Pus;cbn [map] in Pus.
 pose proof (renaming _ _ Datatypes.S Hvs) as Pvs;rewrite fact_rename in Pvs;cbn [map] in Pvs.
 eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G (lift_scope_bound P) (lift_scope_table P) (lift_bound P) (lift_table P) n Zero w
 (lift_scope_model G P HM) (lift_model G P HM) (lift_capacity G P HM) (ArithmeticOrderDeductions.zero _ _) (compact_scope G P n k v u w HM HK HU HV HW))|].
 unfold shift_formula;rewrite next_link_rename.
 eapply next_value;[relax PM|relax PK|relax PN|relax PU|relax PV|relax PW|relax Pus|relax Pvs|eapply and_right;eapply and_right;apply here]. Defined.

End ArithmeticSubstitutionInterchangeLinks.
