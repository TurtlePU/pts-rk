(** All five literal Standard rule branches preserve counted substitution. Their exact source count and target shape transport the internal charge, and both annotated child codes are strictly smaller induction targets. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedStandardLeaves ArithmeticCountedStandardNodes ArithmeticStandardScopeSteps ArithmeticStandardZero ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticHeadPathProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticStandardSubstitutionBudget ArithmeticTermNodesProgram.
Module ArithmeticCountedStandardSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds ArithmeticStandardSubstitutionBudget.ArithmeticStandardSubstitutionBudget ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition leaf_branch G (variable:bool) P n k u v l t j s z a b
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HV:derives G (replacement P n u v l))
 (HS:derives G (scope P n s))
 (HZ:derives G (size P s z))
 (HI:derives G (substituted P k u t a))
 (HO:derives G (substituted P k v s b))
 (BN:derives G (Le (charge j z l) (normal_bound P)))
 (NI:derives G (Le n (old_standard_bound P))) :
 branch (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) G (old_standard_bound P) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query (Succ n) t j s) (result P n a b j z l).
Proof.
 pose proof (push 4 (old_standard_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (push 4 (old_standard_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 4 (old_standard_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite replacement_rename in PHV;cbn [rename_formula rename_term] in PHV.
 pose proof (push 4 (old_standard_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scope_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (push 4 (old_standard_bound P) G _ HZ) as PHZ;unfold raise in PHZ;rewrite size_rename in PHZ;cbn [rename_formula rename_term] in PHZ.
 pose proof (push 4 (old_standard_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite substituted_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (push 4 (old_standard_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite substituted_rename in PHO;cbn [rename_formula rename_term] in PHO.
 pose proof (push 4 (old_standard_bound P) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (push 4 (old_standard_bound P) G _ NI) as PNI;unfold raise in PNI;cbn [rename_formula rename_term] in PNI.

 unfold branch;rewrite ArithmeticStandardZero.leaf_size;unfold raise;rewrite result_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [Succ n;t;j;s] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [Succ n;t;j;s] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [Succ n;t;j;s] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [Succ n;t;j;s] 3 eq_refl (here _ _)) as ES;
 pose proof (external_premise C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query (Succ n) t j s) 0 Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardZero.leaf_size in EN,ET,EJ,ES,PATH.

 eapply (ArithmeticCountedStandardLeaves.leaf _ variable (up_parameters 4 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PNI|apply under;exact PBN| | | |apply under;exact PHI|].
 - unfold scope;eapply ArithmeticFactTransport.transport;[|apply under;exact PHS].
   split;[apply eq_reflexivity|split;[apply symmetry;exact ES|exact tt]].
 - eapply ArithmeticStandardBounds.transport;[exact EN|exact ET|exact EJ|apply eq_reflexivity|exact PATH].
 - unfold size,ArithmeticTermNodesProgram.fact;eapply ArithmeticFactTransport.transport;[|apply under;exact PHZ].
   split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]].
 - unfold substituted;eapply ArithmeticFactTransport.transport;[|apply under;exact PHO].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_branch G q P n k u v l t j s z a b
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HV:derives G (replacement P n u v l))
 (HS:derives G (scope P n s))
 (HZ:derives G (size P s z))
 (HI:derives G (substituted P k u t a))
 (HO:derives G (substituted P k v s b))
 (BN:derives G (Le (charge j z l) (normal_bound P)))
 (HP:derives G (before (property P) s)) :
 branch (ArithmeticStandardScopeSteps.rule q) G (old_standard_bound P) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query (Succ n) t j s) (result P n a b j z l).
Proof.
 pose proof (push 9 (old_standard_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (push 9 (old_standard_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 9 (old_standard_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite replacement_rename in PHV;cbn [rename_formula rename_term] in PHV.
 pose proof (push 9 (old_standard_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scope_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (push 9 (old_standard_bound P) G _ HZ) as PHZ;unfold raise in PHZ;rewrite size_rename in PHZ;cbn [rename_formula rename_term] in PHZ.
 pose proof (push 9 (old_standard_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite substituted_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (push 9 (old_standard_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite substituted_rename in PHO;cbn [rename_formula rename_term] in PHO.
 pose proof (push 9 (old_standard_bound P) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (push 9 (old_standard_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_formula rename_term] in PHP.

 unfold branch;rewrite ArithmeticStandardScopeSteps.rule_size;unfold raise;rewrite result_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [Succ n;t;j;s] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [Succ n;t;j;s] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [Succ n;t;j;s] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [Succ n;t;j;s] 3 eq_refl (here _ _)) as ES;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query (Succ n) t j s) 0 Context [Var 0;Var 5;Var 3;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as LEFT;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query (Succ n) t j s) 1 Context [next q (Var 0);Var 6;Var 4;Var 8] ltac:(cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as RIGHT;
 pose proof (external_premise C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query (Succ n) t j s) 0 Context [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardScopeSteps.rule_size in EN,ET,EJ,ES,PATH,LEFT,RIGHT.

 eapply (result_transport _ (up_parameters 9 P) (up 9 n) (up 9 a) (up 9 b)
 (Add (Var 2) (Add (Var 3) (Var 4))) (up 9 z) (up 9 l) (up 9 n) (up 9 a) (up 9 b) (up 9 j) (up 9 z) (up 9 l));
 [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |].
 - eapply right_equality;[apply charge_equal;[exact EJ|apply eq_reflexivity|apply eq_reflexivity]|apply reflexive].
 - eapply (ArithmeticCountedStandardNodes.node _ q (up_parameters 9 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV| | | | | | | |apply under;exact PHI| |].
   + eapply left_equality;[apply symmetry;apply charge_equal;[exact EJ|apply eq_reflexivity|apply eq_reflexivity]|apply under;exact PBN].
   + eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact ES|apply first_bound]].
   + eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact ES|apply second_bound]].
   + unfold scope;eapply ArithmeticFactTransport.transport;[|apply under;exact PHS].
   split;[apply eq_reflexivity|split;[apply symmetry;exact ES|exact tt]].
   + eapply ArithmeticStandardBounds.transport;[exact EN|exact ET|apply eq_reflexivity|apply eq_reflexivity|exact PATH].
   + eapply ArithmeticStandardBounds.transport;[exact EN|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact LEFT].
   + eapply ArithmeticStandardBounds.transport;[|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact RIGHT].
     destruct q;first [apply successor;exact EN|exact EN].
   + unfold substituted;eapply ArithmeticFactTransport.transport;[|apply under;exact PHO].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]]].
   + unfold size,ArithmeticTermNodesProgram.fact;eapply ArithmeticFactTransport.transport;[|apply under;exact PHZ].
   split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]].
Defined.

End ArithmeticCountedStandardSteps.
