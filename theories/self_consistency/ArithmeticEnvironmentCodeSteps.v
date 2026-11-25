(** Invert the actual EnvScope certificate and existing environment-map
    view. The recorded tail length pays for the two original pairing layers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax.
Module ArithmeticEnvironmentCodeSteps.


Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticEnvironmentCodeSyntax.ArithmeticEnvironmentCodeSyntax.
Definition node_values G P K e n l E t F D u
 (HM:derives G (models P K)) (HP:derives G (at_code P K e E))
 (HS:derives G (scoped P n l E))
 (HV:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t]))
 (HL:derives G (listed P E)) (HT:derives G (entry P t))
 (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e (binary GExtend E t)))
 (HI:derives G (ArithmeticEnvironmentShiftView.point (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) E t F D u)) :
 derives G (output P K e (Succ l) F).
Proof.
 eapply ArithmeticEnvironmentCodeBudget.result_equal;[apply eq_reflexivity|apply symmetry;eapply and_left;exact HI|].
 apply ArithmeticEnvironmentCodeBudget.extension.
 - eapply use_at;[exact HP|exact HS|exact HL|eapply and_left;eapply and_right;exact HI|exact HK|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,first_bound|exact HE].
 - eapply ArithmeticEnvironmentCodeBudget.shift_entry;[exact (original_model G P K HM)|exact (counter_model G P K HM)|exact (numeral_capacity G P K HM)|exact HT|exact HV|eapply and_right;eapply and_right;exact HI|exact HK|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact HE].
Defined.
Definition node_result G P K e n l E t F
 (HM:derives G (models P K)) (HP:derives G (at_code P K e E))
 (HS:derives G (scoped P n l E))
 (HV:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t]))
 (HL:derives G (listed P (binary GExtend E t))) (HF:derives G (mapped P (binary GExtend E t) F))
 (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e (binary GExtend E t))) :
 derives G (output P K e (Succ l) F).
Proof.
 pose proof (ArithmeticEnvironmentNodes.extension_view G (list_bound P) (node_bound P) (node_table P) (list_table P) (entry_bound P) E t (entries_model G P K HM) HL) as LV.
 pose proof (and_left _ _ _ LV) as LL;pose proof (and_right _ _ _ LV) as HT.
 change (derives G (listed P E)) in LL;change (derives G (entry P t)) in HT.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) E t F (environment_model G P K HM) HF) as SV.
 pose proof (push 2 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 2 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 pose proof (push 2 (raw_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scoped_rename in PHS.
 pose proof (push 2 (raw_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite ArithmeticCheckerFacts.fact_rename in PHV.
 pose proof (push 2 (raw_bound P) G _ LL) as PLL;unfold raise in PLL;rewrite listed_rename in PLL.
 pose proof (push 2 (raw_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite entry_rename in PHT.
 pose proof (push 2 (raw_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 2 (raw_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite envelope_rename,binary_rename in PHE.
 unfold ArithmeticEnvironmentShiftView.result in SV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact SV].
 unfold raise;rewrite output_rename;cbn [rename_term].
 eapply node_values;[relax PHM|relax PHP|relax PHS|relax PHV|relax PLL|relax PHT|relax PHK|relax PHE|apply here].
Defined.
Definition empty_branch G P K e E n l F (HM:derives G (models P K))
 (HF:derives G (mapped P E F)) (HE:derives G (envelope e E)) :
 branch ArithmeticHereditaryProgram.scope_empty G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) (output P K e l F).
Proof.
 pose proof (push 1 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 1 (raw_bound P) G _ HF) as PF;unfold raise in PF;rewrite mapped_rename in PF.
 pose proof (push 1 (raw_bound P) G _ HE) as PE;unfold raise in PE;rewrite envelope_rename in PE.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E])::context 1 (raw_bound P) G) (raise 1 (output P K e l F))).
 unfold raise;rewrite output_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 2 eq_refl (here _ _)) as EE;
 assert (FM:derives G (mapped (up_parameters 1 P) (atom GEmpty) (up 1 F))) by
 (eapply ArithmeticCheckerFacts.two_equal;[apply symmetry;exact EE|apply eq_reflexivity|relax PF]);
 pose proof (ArithmeticEnvironmentShiftValues.empty_value G (raw_bound (up_parameters 1 P)) (syntax_table (up_parameters 1 P)) (Succ (syntax_bound (up_parameters 1 P))) (raw_table (up_parameters 1 P)) (up 1 F) (environment_model G (up_parameters 1 P) (up 1 K) (under _ _ _ PM)) FM) as EF end.
 eapply ArithmeticEnvironmentCodeBudget.result_equal;[apply eq_reflexivity|apply symmetry;exact EF|].
 apply ArithmeticRawExponentBudget.input.
 eapply left_equality;[apply addition_left;apply symmetry;exact EE|relax PE].
Defined.
Definition extension_branch G P K e E n l F (HM:derives G (models P K))
 (HP:derives G (before (property P K e) E)) (HL:derives G (listed P E))
 (HF:derives G (mapped P E F)) (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e E)) :
 branch ArithmeticHereditaryProgram.scope_extension G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) (output P K e l F).
Proof.
 pose proof (push 4 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 4 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 4 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 4 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite mapped_rename in PHF.
 pose proof (push 4 (raw_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 4 (raw_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite envelope_rename in PHE.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E])::context 4 (raw_bound P) G) (raise 4 (output P K e l F))).
 unfold raise;rewrite output_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 1 eq_refl (here _ _)) as EL;
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 2 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
 pose proof (external_premise G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) 0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HV end.
 cbn [nth] in EN,EL,EE.
 eapply ArithmeticEnvironmentCodeBudget.result_equal;[exact EL|apply eq_reflexivity|].
 eapply node_result;[relax PHM| |exact HS|exact HV| | | |].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact EE|apply first_bound]].
 - eapply listed_equal;[apply symmetry;exact EE|relax PHL].
 - eapply ArithmeticCheckerFacts.two_equal;[apply symmetry;exact EE|apply eq_reflexivity|relax PHF].
 - eapply left_equality;[apply addition_left;apply symmetry;exact EN|relax PHK].
 - eapply left_equality;[apply addition_left;apply symmetry;exact EE|relax PHE].
Defined.
End ArithmeticEnvironmentCodeSteps.
