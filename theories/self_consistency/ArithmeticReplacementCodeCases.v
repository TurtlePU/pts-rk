(** Every literal raw-replacement clause closes the affine bound.
    Binder annotation and body are both retained and checked. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeBudget ArithmeticEnvironmentCodeEnvelope
 ArithmeticEnvironmentMapScopeSyntax ArithmeticEnvironmentMapScope ArithmeticEnvironmentNodesPreservation ArithmeticEnvironmentLookupReconstruction ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeReserves ArithmeticTermNodesPositive.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeNodes.
Module ArithmeticReplacementCodeCases.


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
Import ArithmeticReplacementCodeSetup.ArithmeticReplacementCodeSetup.
Import ArithmeticReplacementCodeReserves.ArithmeticReplacementCodeReserves.
Import ArithmeticReplacementCodeSyntax.ArithmeticReplacementCodeSyntax.
Import ArithmeticReplacementCodeNodes.ArithmeticReplacementCodeNodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Lemma binder_size lam : local_count (body (ArithmeticRawReplacementProgram.binder_rule lam))=7.
Proof. destruct lam;reflexivity. Qed.
Definition sort_branch G P U K L C t n l E u d e
 (HM:derives G (models P U K L C))
 (HI:derives G (inputs P U K L C t n l E u d e)) :
 branch ArithmeticRawReplacementProgram.sort_rule G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P K L e d u).
Proof.
 pose proof (push 3 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 3 (raw_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.sort_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticRawReplacementProgram.sort_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument G ArithmeticRawReplacementProgram.sort_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 2 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.sort_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 3 eq_refl (here _ _)) as EO end.
 cbn [nth] in EN,EE,EI,EO.
 eapply result_equal;[apply eq_reflexivity|exact EO|].
 eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|].
 eapply left_equality;[apply addition_left;apply symmetry;exact EI|].
 eapply data_source;relax PHI.
Defined.
Definition variable_branch G P U K L C t n l E u d e
 (HM:derives G (models P U K L C))
 (HI:derives G (inputs P U K L C t n l E u d e)) :
 branch ArithmeticRawReplacementProgram.variable_rule G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P K L e d u).
Proof.
 pose proof (push 5 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 5 (raw_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 2 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 3 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HG end.
 cbn [nth] in EN,EE,EI,EO.
 eapply result_equal;[apply eq_reflexivity|exact EO|].
 eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|].
 eapply environment_lookup;[relax PHM|exact HG|].
 eapply left_equality;[apply addition_left;apply symmetry;exact EE|].
 eapply data_environment;relax PHI.
Defined.
Definition binder_branch G P U K L C (lam:bool) t n l E u d e
 (HM:derives G (models P U K L C))
 (HP:derives G (before (property P U K L C) t))
 (HI:derives G (inputs P U K L C t n l E u d e)) :
 branch (ArithmeticRawReplacementProgram.binder_rule lam) G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P K L e d u).
Proof.
 pose proof (push 7 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 7 (raw_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI.
 pose proof (push 7 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 unfold branch;rewrite binder_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)] [n;E;t;u] 0 ltac:(destruct lam;reflexivity) (here _ _)) as EN;
 pose proof (argument G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)] [n;E;t;u] 1 ltac:(destruct lam;reflexivity) (here _ _)) as EE;
 pose proof (argument G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)] [n;E;t;u] 2 ltac:(destruct lam;reflexivity) (here _ _)) as EI;
 pose proof (argument G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)] [n;E;t;u] 3 ltac:(destruct lam;reflexivity) (here _ _)) as EO;
 pose proof (recursive_premise G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(destruct lam;cbn;lia) ltac:(destruct lam;reflexivity) (here _ _)) as FA;
 pose proof (recursive_premise G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [Var 1;Var 6] ltac:(destruct lam;cbn;lia) ltac:(destruct lam;reflexivity) (here _ _)) as FM;
 pose proof (recursive_premise G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 2 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] ltac:(destruct lam;cbn;lia) ltac:(destruct lam;reflexivity) (here _ _)) as FB end.
 rewrite binder_size in EN,EE,EI,EO,FA,FM,FB.
 cbn [nth] in EN,EE,EI,EO.
 match goal with |-derives ?G _=>assert (IA:derives G (inputs (up_parameters 7 P) (up 7 U) (up 7 K) (up 7 L) (up 7 C) (binary (if lam then TLam else TPi) (Var 2) (Var 3)) (Var 0) (up 7 l) (Var 1) (binary (if lam then TLam else TPi) (Var 4) (Var 5)) (up 7 d) (up 7 e))) end.
 { eapply inputs_n;[apply symmetry;exact EN|].
   eapply inputs_E;[apply symmetry;exact EE|].
   eapply inputs_t;[apply symmetry;exact EI|].
   eapply inputs_u;[apply symmetry;exact EO|relax PHI]. }
 eapply result_equal;[apply eq_reflexivity|exact EO|].
 eapply binder_result;[relax PHM|relax PHP| | |exact IA|exact FA|exact FB|exact FM].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
Defined.
Definition application_branch G P U K L C t n l E u d e
 (HM:derives G (models P U K L C))
 (HP:derives G (before (property P U K L C) t))
 (HI:derives G (inputs P U K L C t n l E u d e)) :
 branch ArithmeticRawReplacementProgram.application_rule G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P K L e d u).
Proof.
 pose proof (push 6 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 6 (raw_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI.
 pose proof (push 6 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 2 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 3 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (recursive_premise G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as FB end.
 cbn [nth] in EN,EE,EI,EO.
 match goal with |-derives ?G _=>assert (IA:derives G (inputs (up_parameters 6 P) (up 6 U) (up 6 K) (up 6 L) (up 6 C) (binary TApp (Var 2) (Var 3)) (Var 0) (up 6 l) (Var 1) (binary TApp (Var 4) (Var 5)) (up 6 d) (up 6 e))) end.
 { eapply inputs_n;[apply symmetry;exact EN|].
   eapply inputs_E;[apply symmetry;exact EE|].
   eapply inputs_t;[apply symmetry;exact EI|].
   eapply inputs_u;[apply symmetry;exact EO|relax PHI]. }
 eapply result_equal;[apply eq_reflexivity|exact EO|].
 eapply (node_result _ _ _ _ _ _ AppNode);[relax PHM|relax PHP| | |exact IA|exact FA|exact FB| | | |apply reflexive|apply ArithmeticReplacementCodeBudget.input_lower].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
 - eapply data_scope;exact IA.
 - eapply data_list;exact IA.
 - eapply data_environment;exact IA.
Defined.
End ArithmeticReplacementCodeCases.
Print Assumptions ArithmeticReplacementCodeCases.sort_branch.
Print Assumptions ArithmeticReplacementCodeCases.variable_branch.
Print Assumptions ArithmeticReplacementCodeCases.binder_branch.
Print Assumptions ArithmeticReplacementCodeCases.application_branch.
