(** Discharge all five literal Standard rules under bounded offsets. Both annotated children retain their original target-code induction obligations and exact counts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetLeaves ArithmeticStandardOffsetNodes ArithmeticStandardScopeSteps ArithmeticStandardZero ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticHeadPathProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticStandardOffsetSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition leaf_branch G (variable:bool) P n k e t j u a b
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HD:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u))
 (HI:derives G (shifted P k e t a))
 (HO:derives G (shifted P k e u b))
 (HB:derives G (Le (ArithmeticStandardProgram.query (Add n e) a j b) (new_standard_bound P))) :
 branch (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) G (old_standard_bound P) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query n t j u) (output P n e a j b).
Proof.
 pose proof (push 4 (old_standard_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 4 (old_standard_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 4 (old_standard_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [rename_formula] in PHD;cbn [rename_term map] in PHD.
 pose proof (push 4 (old_standard_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scope_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 4 (old_standard_bound P) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;rewrite shifted_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 4 (old_standard_bound P) G _ HO) as PHO;unfold raise in PHO;cbn [rename_formula] in PHO;rewrite shifted_rename in PHO;cbn [rename_term map] in PHO.
 pose proof (push 4 (old_standard_bound P) G _ HB) as PHB;unfold raise in PHB;unfold ArithmeticStandardProgram.query in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 unfold branch;rewrite ArithmeticStandardZero.leaf_size;unfold raise;rewrite output_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (external_premise C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardZero.leaf_size in EN,ET,EJ,EU,PATH.
 eapply (ArithmeticStandardOffsetLeaves.leaf _ variable (up_parameters 4 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHD| | |apply under;exact PHI| |apply under;exact PHB].
 - eapply ArithmeticStandardBounds.transport;[exact EN|exact ET|exact EJ|apply eq_reflexivity|exact PATH].
 - unfold scope;eapply ArithmeticFactTransport.transport;[|apply under;exact PHS].
   split;[apply eq_reflexivity|split;[apply symmetry;exact EU|exact tt]].
 - unfold shifted;eapply ArithmeticFactTransport.transport;[|apply under;exact PHO].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EU|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_branch G q P n k e t j u a b
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HD:derives G (Le e (src_bound P)))
 (HI:derives G (shifted P k e t a))
 (HO:derives G (shifted P k e u b))
 (HB:derives G (Le (ArithmeticStandardProgram.query (Add n e) a j b) (new_standard_bound P)))
 (HP:derives G (before (property P) u))
 (HS:derives G (scope P n u)) :
 branch (ArithmeticStandardScopeSteps.rule q) G (old_standard_bound P) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query n t j u) (output P n e a j b).
Proof.
 pose proof (push 9 (old_standard_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 9 (old_standard_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 9 (old_standard_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [rename_formula] in PHD;cbn [rename_term map] in PHD.
 pose proof (push 9 (old_standard_bound P) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;rewrite shifted_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 9 (old_standard_bound P) G _ HO) as PHO;unfold raise in PHO;cbn [rename_formula] in PHO;rewrite shifted_rename in PHO;cbn [rename_term map] in PHO.
 pose proof (push 9 (old_standard_bound P) G _ HB) as PHB;unfold raise in PHB;unfold ArithmeticStandardProgram.query in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 9 (old_standard_bound P) G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push 9 (old_standard_bound P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term map] in PHS.
 unfold branch;rewrite ArithmeticStandardScopeSteps.rule_size;unfold raise;rewrite output_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P)) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 5;Var 3;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as LEFT;
 pose proof (recursive_premise C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 1 Context [next q (Var 0);Var 6;Var 4;Var 8] ltac:(cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as RIGHT;
 pose proof (external_premise C (ArithmeticStandardScopeSteps.rule q) (old_path_table P) (Succ (old_path_bound P)) (old_standard_table P) (Succ (old_standard_bound P))
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardScopeSteps.rule_size in EN,ET,EJ,EU,LEFT,RIGHT,PATH.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EJ|apply eq_reflexivity|].
 eapply (ArithmeticStandardOffsetNodes.node _ q (up_parameters 9 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHD| | | | | | |apply under;exact PHI| |].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EU|apply first_bound]].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EU|apply second_bound]].
 - unfold scope;eapply ArithmeticFactTransport.transport;[|apply under;exact PHS].
   split;[apply eq_reflexivity|split;[apply symmetry;exact EU|exact tt]].
 - eapply ArithmeticStandardBounds.transport;[exact EN|exact ET|apply eq_reflexivity|apply eq_reflexivity|exact PATH].
 - eapply ArithmeticStandardBounds.transport;[exact EN|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact LEFT].
 - eapply ArithmeticStandardBounds.transport;[apply next_equal;exact EN|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact RIGHT].
 - unfold shifted;eapply ArithmeticFactTransport.transport;[|apply under;exact PHO].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EU|split;[apply eq_reflexivity|exact tt]]]].
 - eapply left_equality;[apply symmetry;apply ArithmeticFactTransport.call_equal|apply under;exact PHB].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EJ|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticStandardOffsetSteps.
