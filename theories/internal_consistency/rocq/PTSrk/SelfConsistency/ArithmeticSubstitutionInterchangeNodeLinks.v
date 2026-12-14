(** Uniform application and binder replacement links for interchange. Scopes follow the original source links, insertion completion supplies the commuting Shift, and compacted substitution links stay in one fixed model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier ArithmeticSubstitutionInterchangeLinks ArithmeticSubstitutionInterchangeOperations ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionTransportLinks ArithmeticModelCarrier ArithmeticShiftNodeSquare ArithmeticSubstitutionNodeView.
Module ArithmeticSubstitutionInterchangeNodeLinks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax.ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier.ArithmeticSubstitutionInterchangeCarrier ArithmeticSubstitutionInterchangeLinks.ArithmeticSubstitutionInterchangeLinks ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition child_scope G P q n v vb (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (source_bound P)))
 (HV:derives G (scoped P n v)) (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (source_table P) (Succ (source_bound P)) v vb)) : derives G (scoped P (next q n) vb).
Proof. exact (ArithmeticSubstitutionTransportLinks.replacement_scope G q _ _ _ _ n v vb (source_model G P HM) (input_model G P HM) (input_capacity G P HM) HN HV HL). Defined.
Definition child_shift G P q j v sv vb svb (HM:derives G (conditions P)) (HJ:derives G (Le (Succ j) (source_bound P)))
 (HR:derives G (shifted P j v sv))
 (Hv:derives G (ArithmeticSubstitutionBinaryConstructors.link q (source_table P) (Succ (source_bound P)) v vb))
 (Hsv:derives G (ArithmeticSubstitutionBinaryConstructors.link q (source_table P) (Succ (source_bound P)) sv svb)) : derives G (shifted P (next q j) vb svb).
Proof.
 destruct q;cbn [next ArithmeticSubstitutionBinaryConstructors.link] in Hv,Hsv |- *.
 - exact (ArithmeticSubstitutionInterchangeOperations.next_shift G P j v sv vb svb HM HJ HR Hv Hsv).
 - exact (ArithmeticSubstitutionInterchangeOperations.next_shift G P j v sv vb svb HM HJ HR Hv Hsv).
 - eapply transport;[|exact HR]. split;[apply eq_reflexivity|split;[exact Hv|split;[exact Hsv|exact tt]]]. Defined.
Definition result P q k w ub vb:=BEx (lift_bound P)
 (And (ArithmeticSubstitutionBinaryConstructors.link q (shift_term (output_table P)) (Succ (shift_term (output_bound P))) (shift_term w) (Var 0))
 (link (rename_parameters Datatypes.S P) (next q (shift_term k)) (shift_term vb) (shift_term ub) (Var 0))).
Lemma result_rename P q k w ub vb f : rename_formula f (result P q k w ub vb)=result (rename_parameters f P) q (rename_term f k) (rename_term f w) (rename_term f ub) (rename_term f vb).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite ArithmeticSubstitutionBinaryConstructors.link_rename,link_rename,parameters_shift;cbn [rename_term];rewrite next_rename,!rename_shift;reflexivity. Qed.
Lemma next_substitution q t f : subst_term f (next q t)=next q (subst_term f t).
Proof. destruct q;reflexivity. Qed.
Definition introduce G P q k w ub vb wb (HB:derives G (Le wb (lift_bound P)))
 (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (output_table P) (Succ (output_bound P)) w wb))
 (HS:derives G (link P (next q k) vb ub wb)) : derives G (result P q k w ub vb).
Proof.
 apply (ex_intro _ _ wb);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticSubstitutionNodeView.link_subst,link_subst,parameters_inst;cbn [subst_term replace_zero];rewrite next_substitution,!instantiate_shift_term.
 apply and_intro;[exact HB|apply and_intro;assumption]. Defined.
Definition binder_value G P q k w ub vb wb (HQ:q<>AppNode) (HM:derives G (conditions P))
 (HL:derives G (shifted P Zero w wb)) (HS:derives G (link P (Succ k) vb ub wb)) : derives G (result P q k w ub vb).
Proof.
 apply (introduce G P q k w ub vb wb);[apply reflects;exact (field_bound G (lift_table P) (Succ (lift_bound P)) Shift [Zero;w;wb] 2 HL)| |].
 - destruct q;try (exfalso;apply HQ;reflexivity);exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Shift [Zero;w;wb] (lift_to_output G P HM) (lift_model G P HM) (output_model G P HM) HL).
 - destruct q;try (exfalso;apply HQ;reflexivity);exact HS. Defined.
Definition construct G P q n k v u w ub vb (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HN:derives G (Le (Succ (Succ n)) (source_bound P)))
 (HU:derives G (scoped P (Succ n) u)) (HV:derives G (scoped P n v)) (HW:derives G (link P k v u w))
 (Hus:derives G (ArithmeticSubstitutionBinaryConstructors.link q (source_table P) (Succ (source_bound P)) u ub))
 (Hvs:derives G (ArithmeticSubstitutionBinaryConstructors.link q (source_table P) (Succ (source_bound P)) v vb)) : derives G (result P q k w ub vb).
Proof.
 destruct q;cbn [ArithmeticSubstitutionBinaryConstructors.link] in Hus,Hvs.
 - pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
   eapply ex_elim;[exact (construct_next G P n k v u w ub vb HM HK HN HU HV HW Hus Hvs)|].
   unfold shift_formula;rewrite result_rename.
   eapply binder_value;[discriminate|relax PM|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
 - pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
   eapply ex_elim;[exact (construct_next G P n k v u w ub vb HM HK HN HU HV HW Hus Hvs)|].
   unfold shift_formula;rewrite result_rename.
   eapply binder_value;[discriminate|relax PM|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
 - eapply (introduce G P AppNode k w ub vb w).
   + eapply transitive;[apply reflects;exact (field_bound G (compact_table P) (Succ (compact_bound P)) Substitute [k;v;u;w] 3 HW)|exact (compact_to_lift G P HM)].
   + apply eq_reflexivity.
   + eapply transport;[|exact HW]. split;[apply eq_reflexivity|split;[exact Hvs|split;[exact Hus|split;[apply eq_reflexivity|exact tt]]]]. Defined.

End ArithmeticSubstitutionInterchangeNodeLinks.
