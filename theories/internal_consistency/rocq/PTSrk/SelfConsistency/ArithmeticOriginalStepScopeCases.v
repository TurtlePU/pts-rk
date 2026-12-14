(** Scope preservation for beta and the six annotated original step clauses. Use literal source Scope inversion, scoped substitution and strict source-child descent; every output query bound is derived from the actual parent step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepScopeSyntax ArithmeticOriginalStepProgram ArithmeticStandardCongruenceSyntax ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticSubstitutionScope ArithmeticBetaPrefix ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticCallCongruence.
Module ArithmeticOriginalStepScopeCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOriginalStepScopeSyntax.ArithmeticOriginalStepScopeSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition node G q side B R V Q W U n a b c (HM:derives G (models B R V Q W U))
 (HP:derives G (before (property B R V Q W U) (binary (tag q) a b)))
 (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b]))
 (HE:derives G (ArithmeticOriginalStepProgram.fact V Q (ArithmeticStandardCongruenceSyntax.child_context q side n) (ArithmeticStandardCongruenceSyntax.child side a b) c))
 (HB:derives G (Le (invoke Scope [n;ArithmeticStandardCongruenceSyntax.output q side a b c]) W)) : derives G (fact U (Succ W) Scope [n;ArithmeticStandardCongruenceSyntax.output q side a b c]).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q B R n a b (source_model G B R V Q W U HM) HS) as HC.
 destruct side;cbn [ArithmeticStandardCongruenceSyntax.output ArithmeticStandardCongruenceSyntax.child ArithmeticStandardCongruenceSyntax.child_context] in HE,HB |- *.
 - eapply ArithmeticScopeConstructors.node;[exact (target_model G B R V Q W U HM)| | |exact HB].
   + eapply (use_at _ B R V Q W U a n c);[exact (prior_value G B R V Q W U (binary (tag q) a b) a HP (first_bound G (tag q) a b))|eapply and_left;exact HC|exact HE].
   + eapply export_scope;[exact HM|eapply and_right;exact HC].
 - eapply ArithmeticScopeConstructors.node;[exact (target_model G B R V Q W U HM)| | |exact HB].
   + eapply export_scope;[exact HM|eapply and_left;exact HC].
   + eapply (use_at _ B R V Q W U b (next q n) c);[exact (prior_value G B R V Q W U (binary (tag q) a b) b HP (second_bound G (tag q) a b))|eapply and_right;exact HC|exact HE].
Defined.
Definition beta G B R V Q W U n a b c d (HM:derives G (models B R V Q W U)) (HS:derives G (fact R (Succ B) Scope [n;ArithmeticBetaPrefix.redex a b c])) (HE:derives G (fact R (Succ B) Substitute [Zero;c;b;d])) : derives G (fact U (Succ W) Scope [n;d]).
Proof.
 pose proof (ArithmeticScopeViews.node_children G AppNode B R n (binary TLam a b) c (source_model G B R V Q W U HM) HS) as HA.
 pose proof (ArithmeticScopeViews.node_children G LamNode B R n a b (source_model G B R V Q W U HM) (and_left _ _ _ HA)) as HL.
 eapply ArithmeticSubstitutionScope.scope_substitute;[exact (small_capacity G B R V Q W U HM)|exact (source_model G B R V Q W U HM)|exact (target_model G B R V Q W U HM)|apply ArithmeticOrderDeductions.zero|eapply and_right;exact HL| |exact HE].
 eapply export_scope;[exact HM|eapply and_right;exact HA].
Defined.
Definition node_rule q (side:bool):=if side then ArithmeticOriginalStepProgram.left_rule q else ArithmeticOriginalStepProgram.right_rule q.
Lemma node_size q side : local_count (body (node_rule q side))=4.
Proof. destruct side;[apply ArithmeticOriginalStepProgram.left_size|apply ArithmeticOriginalStepProgram.right_size]. Qed.
Definition node_branch G q side B R V Q W U n t u (HM:derives G (models B R V Q W U)) (HP:derives G (before (property B R V Q W U) t)) (HS:derives G (fact R (Succ B) Scope [n;t])) (HB:derives G (Le (invoke Scope [n;u]) W)) : branch (node_rule q side) G V R (Succ B) Q (Succ V) (ArithmeticOriginalStepProgram.query n t u) (fact U (Succ W) Scope [n;u]).
Proof.
 pose proof (push 4 V G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 4 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (push 4 V G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 pose proof (push 4 V G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [map rename_term] in PHB.
 unfold branch;rewrite node_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q side) R (Succ B) Q (Succ V) Context [Var 0;binary (tag q) (Var 1) (Var 2);ArithmeticStandardCongruenceSyntax.output q side (Var 1) (Var 2) (Var 3)] [n;t;u] 0 ltac:(destruct side;reflexivity) (here _ _)) as EN;
 pose proof (argument C (node_rule q side) R (Succ B) Q (Succ V) Context [Var 0;binary (tag q) (Var 1) (Var 2);ArithmeticStandardCongruenceSyntax.output q side (Var 1) (Var 2) (Var 3)] [n;t;u] 1 ltac:(destruct side;reflexivity) (here _ _)) as ET;
 pose proof (argument C (node_rule q side) R (Succ B) Q (Succ V) Context [Var 0;binary (tag q) (Var 1) (Var 2);ArithmeticStandardCongruenceSyntax.output q side (Var 1) (Var 2) (Var 3)] [n;t;u] 2 ltac:(destruct side;reflexivity) (here _ _)) as EU;
 pose proof (recursive_premise C (node_rule q side) R (Succ B) Q (Succ V) (ArithmeticOriginalStepProgram.query n t u) 0 Context [ArithmeticStandardCongruenceSyntax.child_context q side (Var 0);ArithmeticStandardCongruenceSyntax.child side (Var 1) (Var 2);Var 3] ltac:(destruct side;cbn;lia) ltac:(destruct side;reflexivity) (here _ _)) as STEP end.
 rewrite node_size in EN,ET,EU,STEP;cbn [nth] in EN,ET,EU.
 eapply two_equal;[exact EN|exact EU|].
 eapply (node _ q side (up 4 B) (up 4 R) (up 4 V) (up 4 Q) (up 4 W) (up 4 U) (Var 0) (Var 1) (Var 2) (Var 3)).
 - apply under;exact PHM.
 - eapply ArithmeticPrefixRules.restrict;[apply under;exact PHP|eapply right_equality;[exact ET|apply reflexive]].
 - eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply under;exact PHS].
 - exact STEP.
 - eapply left_equality;[apply symmetry,ArithmeticCallCongruence.call_two_equal;[exact EN|exact EU]|apply under;exact PHB].
Defined.
Definition beta_branch G B R V Q W U n t u (HM:derives G (models B R V Q W U)) (HS:derives G (fact R (Succ B) Scope [n;t])) : branch ArithmeticOriginalStepProgram.beta_rule G V R (Succ B) Q (Succ V) (ArithmeticOriginalStepProgram.query n t u) (fact U (Succ W) Scope [n;u]).
Proof.
 pose proof (push 5 V G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 5 V G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 unfold branch;rewrite ArithmeticOriginalStepProgram.beta_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ V) Context [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ V) Context [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;t;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ V) Context [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;t;u] 2 eq_refl (here _ _)) as EU;
 pose proof (external_premise C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ V) (ArithmeticOriginalStepProgram.query n t u) 0 Substitute [Zero;Var 3;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as SUB end.
 rewrite ArithmeticOriginalStepProgram.beta_size in EN,ET,EU,SUB;cbn [nth] in EN,ET,EU.
 eapply two_equal;[exact EN|exact EU|].
 eapply (beta _ (up 5 B) (up 5 R) (up 5 V) (up 5 Q) (up 5 W) (up 5 U) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4));[apply under;exact PHM|eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply under;exact PHS]|exact SUB].
Defined.

End ArithmeticOriginalStepScopeCases.
