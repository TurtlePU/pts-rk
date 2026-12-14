(** One fixed elementary envelope for pullback: its seed contains all existing substitution/standardization output carriers, and its recursive constructor bound reuses progress. It supports fresh beta results and changed structural ancestors uniformly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressBounds ArithmeticStandardExtensionBounds ArithmeticCountedModelBounds ArithmeticNormalStepProgram ArithmeticExponentLaws.
Module ArithmeticPullbackBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition seed B:=Add (ArithmeticCountedModelBounds.nodes B) (Add (ArithmeticStandardExtensionBounds.final_common B)
 (Add (ArithmeticStandardExtensionBounds.final_normal B)
 (Add (ArithmeticStandardExtensionBounds.final_path B) (ArithmeticStandardExtensionBounds.final_standard B)))).
Definition limit B:=ArithmeticStandardProgressBounds.limit (seed B).
Definition output B n u s:=ArithmeticStandardProgressBounds.output (seed B) n u s.
Lemma seed_rename B f : rename_term f (seed B)=seed (rename_term f B).
Proof. unfold seed;cbn [rename_term];rewrite ArithmeticCountedModelBounds.nodes_rename,ArithmeticStandardExtensionBounds.final_common_rename,ArithmeticStandardExtensionBounds.final_normal_rename,ArithmeticStandardExtensionBounds.final_path_rename,ArithmeticStandardExtensionBounds.final_standard_rename;reflexivity. Qed.
Lemma seed_subst B f : subst_term f (seed B)=seed (subst_term f B).
Proof. unfold seed;cbn [subst_term];rewrite ArithmeticCountedModelBounds.nodes_subst,ArithmeticStandardExtensionBounds.final_common_subst,ArithmeticStandardExtensionBounds.final_normal_subst,ArithmeticStandardExtensionBounds.final_path_subst,ArithmeticStandardExtensionBounds.final_standard_subst;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;rewrite ArithmeticStandardProgressBounds.limit_rename,seed_rename;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit;rewrite ArithmeticStandardProgressBounds.limit_subst,seed_subst;reflexivity. Qed.
Lemma output_rename B n u s f : rename_formula f (output B n u s)=output (rename_term f B) (rename_term f n) (rename_term f u) (rename_term f s).
Proof. unfold output;rewrite ArithmeticStandardProgressBounds.output_rename,seed_rename;reflexivity. Qed.
Lemma output_subst B n u s f : subst_formula f (output B n u s)=output (subst_term f B) (subst_term f n) (subst_term f u) (subst_term f s).
Proof. unfold output;rewrite ArithmeticStandardProgressBounds.output_subst,seed_subst;reflexivity. Qed.
Definition nodes_seed G B : derives G (Le (ArithmeticCountedModelBounds.nodes B) (seed B)).
Proof. apply extend_right. Defined.
Definition common_seed G B : derives G (Le (ArithmeticStandardExtensionBounds.final_common B) (seed B)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition normal_seed G B : derives G (Le (ArithmeticStandardExtensionBounds.final_normal B) (seed B)).
Proof. do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition path_seed G B : derives G (Le (ArithmeticStandardExtensionBounds.final_path B) (seed B)).
Proof. do 3 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition standard_seed G B : derives G (Le (ArithmeticStandardExtensionBounds.final_standard B) (seed B)).
Proof. do 3 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply ArithmeticDigitBounds.extend_left. Defined.
Definition source_seed G B : derives G (Le B (seed B)).
Proof. eapply transitive;[apply ArithmeticStandardExtensionBounds.source_common|apply common_seed]. Defined.
Definition substitution_seed G B : derives G (Le (ArithmeticCountedModelBounds.sub B) (seed B)).
Proof. eapply transitive;[apply ArithmeticStandardExtensionBounds.field_substitution|eapply transitive;[apply ArithmeticStandardExtensionBounds.normal_fields|apply normal_seed]]. Defined.
Definition seed_limit G B : derives G (Le (seed B) (limit B)).
Proof. apply ArithmeticStandardProgressBounds.source_cover. Defined.
Definition source_limit G B : derives G (Le B (limit B)).
Proof. eapply transitive;[apply source_seed|apply seed_limit]. Defined.
Definition progress_monotone G A B (HB:derives G (Le A B)) :
 derives G (Le (ArithmeticStandardProgressBounds.limit A) (ArithmeticStandardProgressBounds.limit B)).
Proof. apply ArithmeticExponentLaws.monotone,level_monotone,ArithmeticShiftEnvelopes.monotone;apply ArithmeticAdditionOrder.monotone;exact HB. Defined.
Definition progress_limit G B : derives G (Le (ArithmeticStandardProgressBounds.limit B) (limit B)).
Proof. apply progress_monotone,source_seed. Defined.
Definition enlarge_output G A B n u s (HB:derives G (Le A B))
 (HS:derives G (ArithmeticStandardProgressBounds.output A n u s)) : derives G (ArithmeticStandardProgressBounds.output B n u s).
Proof. eapply enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply ArithmeticAdditionOrder.left_monotone;exact HB|apply reflexive]|exact HS]. Defined.
Definition progress_output G B n u s (HS:derives G (ArithmeticStandardProgressBounds.output B n u s)) : derives G (output B n u s).
Proof. eapply enlarge_output;[apply source_seed|exact HS]. Defined.
Definition original G B n u s (HS:derives G (Le s B)) : derives G (output B n u s).
Proof. apply ArithmeticStandardProgressBounds.original;eapply transitive;[exact HS|apply source_seed]. Defined.
Definition substitution G B n u s (HS:derives G (Le s (ArithmeticCountedModelBounds.sub B))) : derives G (output B n u s).
Proof. apply ArithmeticStandardProgressBounds.original;eapply transitive;[exact HS|apply substitution_seed]. Defined.
Definition node G q B n a b x y (HX:derives G (output B n a x)) (HY:derives G (output B (ArithmeticBinaryConstructors.next q n) b y)) :
 derives G (output B n (binary (tag q) a b) (binary (tag q) x y)).
Proof. exact (ArithmeticStandardProgressBounds.node G q (seed B) n a b x y HX HY). Defined.
Definition result_cover G B n u s (HN:derives G (Le n B)) (HU:derives G (Le u B)) (HS:derives G (output B n u s)) : derives G (Le s (limit B)).
Proof. eapply ArithmeticStandardProgressBounds.result_cover;[eapply transitive;[exact HN|apply source_seed]|eapply transitive;[exact HU|apply source_seed]|exact HS]. Defined.
Definition step_bound G B n t u s (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HU:derives G (Le u B)) (HS:derives G (output B n u s)) :
 derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;s]) (limit B)).
Proof. eapply ArithmeticStandardProgressBounds.step_bound;[eapply transitive;[exact HN|apply source_seed]|eapply transitive;[exact HT|apply source_seed]|eapply transitive;[exact HU|apply source_seed]|exact HS]. Defined.
Definition nonlambda_bound G B t (HT:derives G (Le t B)) : derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) (limit B)).
Proof. apply ArithmeticStandardProgressBounds.nonlambda_bound;eapply transitive;[exact HT|apply source_seed]. Defined.

End ArithmeticPullbackBounds.
