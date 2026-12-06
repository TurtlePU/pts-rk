(** Construct the target original beta substitution from actual raw source/body/argument replacements. Raw output scopes and the existing single-substitution constructor supply a witness; checked interchange identifies it with the actual raw contractum. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInitialization ArithmeticRawReplacementProgram ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementScope ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax.
Module ArithmeticRawBetaCompletion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Definition add_one G a : derives G (Eq (Add a (Succ Zero)) (Succ a)).
Proof. eapply transitivity;[apply arithmetic,addition_successor|apply successor;apply arithmetic,addition_zero]. Defined.
Definition body_scope G P n k E D t h (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HS:derives G (input P Scope [Succ k;t]))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;h])) :
 derives G (syntax P Scope [Succ n;h]).
Proof.
 assert (HB:derives G (Le (Succ Zero) (ArithmeticRawReplacementTotalSetup.source_bound (total P)))) by
 (eapply transitive;[apply successor_monotone,ArithmeticOrderDeductions.zero|eapply transitive;[exact (input_field G P Scope [Succ k;t] 0 HS)|exact (ArithmeticRawInterchangeSetup.input_cover G P HM)]]).
 pose proof (ArithmeticRawInterchangeInitialization.initialize G P n k E D HM HE HB HF) as ST.
 eapply transport;[|eapply (ArithmeticRawReplacementScope.at_offset G (total P) t n k E (Succ Zero) (lifted D) h);
 [exact (total_conditions G P HM)|exact HE| | | |]].
 - split;[apply add_one|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|exact (input_source G P Scope [Succ k;t] HM HS)];
   split;[apply symmetry,add_one|split;[apply eq_reflexivity|exact tt]].
 - eapply and_left;do 2 eapply and_right;exact ST.
 - eapply transport;[|eapply and_left;do 3 eapply and_right;exact ST];
   split;[apply symmetry;apply arithmetic,addition_successor|split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]]].
 - eapply transport;[|exact HJ];split;[apply symmetry,add_one|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition beta G P n k E D u t s x h w
 (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E))
 (HU:derives G (source P k u))
 (HS:derives G (input P Scope [Succ k;t]))
 (HI:derives G (input P Substitute [Zero;u;t;s]))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;u;w]))
 (HC:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target (bound P)) (completion_bound P))) :
 derives G (target P Substitute [Zero;w;h;x]).
Proof.
 pose proof (ArithmeticRawReplacementScope.replacement_scope G (total P) n k E u w (total_conditions G P HM) HE HU HW) as SW.
 pose proof (body_scope G P n k E D t h HM HE HS HF HJ) as SH.
 pose proof (ArithmeticExistingRawSubstitution.construct G (bound P) (syntax_table P) (completion_bound P) (completion_table P) n Zero w h
 (syntax_model G P HM) (completion_model G P HM) HC SW SH (ArithmeticOrderDeductions.zero _ _)) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?lifted_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite base_scoped_rename in PHE;cbn [map rename_term] in PHE;rewrite ?lifted_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite source_rename in PHU;cbn [map rename_term] in PHU;rewrite ?lifted_rename in PHU.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite input_rename in PHS;cbn [map rename_term] in PHS;rewrite ?lifted_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite input_rename in PHI;cbn [map rename_term] in PHI;rewrite ?lifted_rename in PHI.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite raw_rename in PHF;cbn [map rename_term] in PHF;rewrite ?lifted_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;rewrite raw_rename in PHL;cbn [map rename_term] in PHL;rewrite ?lifted_rename in PHL.
 pose proof (renaming _ _ Datatypes.S HJ) as PHJ;rewrite raw_rename in PHJ;cbn [map rename_term] in PHJ;rewrite ?lifted_rename in PHJ.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW;rewrite ?lifted_rename in PHW.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite target_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>assert (EQ:derives C (Eq (Var 0) (shift_term x))) end.
 - eapply ArithmeticRawInterchangeInitialization.beta;
 [relax PHM|relax PHE|relax PHU|relax PHS|relax PHI|relax PHF|relax PHL|relax PHJ|relax PHW|eapply and_right;apply here].
 - eapply transport;[|eapply and_right;apply here].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]]].
Defined.

End ArithmeticRawBetaCompletion.
