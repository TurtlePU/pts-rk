(** Rebuild original EnvScope from an actual map. New scope heads are
    bounded explicitly; recursive heads decrease under the parent code. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticShiftScope ArithmeticHereditaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentMapScopeSyntax.
Module ArithmeticEnvironmentMapScopeSteps.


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
Import ArithmeticEnvironmentMapScopeSyntax.ArithmeticEnvironmentMapScopeSyntax.

Definition node_values G P n l E t F D u
 (HM:derives G (models P)) (HP:derives G (at_code P E)) (HS:derives G (scoped P n l E))
 (HV:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t]))
 (HC:derives G (Le (head n (Succ l) F) (raw_bound P)))
 (HI:derives G (ArithmeticEnvironmentShiftView.point (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) E t F D u)) :
 derives G (output P n (Succ l) F).
Proof.
 pose proof (and_left _ _ _ HI) as EF.
 assert (HD:derives G (Le (head n (Succ l) (binary GExtend D u)) (raw_bound P))).
 { eapply head_equal;[apply eq_reflexivity|apply eq_reflexivity|exact EF|exact HC]. }
 eapply output_equal;[apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact EF|].
 eapply ArithmeticHereditaryConstructors.scope_extension;[exact (environment_model G P HM)| | |exact HD].
 - eapply use_at;[exact HP|exact HS|eapply and_left;eapply and_right;exact HI|].
   eapply transitive;[apply head_tail|exact HD].
 - eapply ArithmeticShiftScope.scope_shift;[exact (original_model G P HM)|exact HV|eapply and_right;eapply and_right;exact HI|].
   eapply entry_head;[exact HM|exact HD|apply forget_successor,second_bound].
Defined.
Definition node_result G P n l E t F
 (HM:derives G (models P)) (HP:derives G (at_code P E)) (HS:derives G (scoped P n l E))
 (HV:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t]))
 (HF:derives G (mapped P (binary GExtend E t) F))
 (HC:derives G (Le (head n (Succ l) F) (raw_bound P))) : derives G (output P n (Succ l) F).
Proof.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) E t F (environment_model G P HM) HF) as SV.
 pose proof (push 2 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 2 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 pose proof (push 2 (raw_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scoped_rename in PHS.
 pose proof (push 2 (raw_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite ArithmeticCheckerFacts.fact_rename in PHV.
 pose proof (push 2 (raw_bound P) G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite head_rename in PHC.
 unfold ArithmeticEnvironmentShiftView.result in SV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact SV].
 unfold raise;rewrite output_rename;cbn [rename_term].
 eapply node_values;[relax PHM|relax PHP|relax PHS|relax PHV|relax PHC|apply here].
Defined.
Definition empty_branch G P E n l F (HM:derives G (models P))
 (HF:derives G (mapped P E F)) (HC:derives G (Le (head n l F) (raw_bound P))) :
 branch ArithmeticHereditaryProgram.scope_empty G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) (output P n l F).
Proof.
 pose proof (push 1 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 1 (raw_bound P) G _ HF) as PF;unfold raise in PF;rewrite mapped_rename in PF.
 pose proof (push 1 (raw_bound P) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite head_rename in PC.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E])::context 1 (raw_bound P) G) (raise 1 (output P n l F))).
 unfold raise;rewrite output_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 1 eq_refl (here _ _)) as EL;
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 2 eq_refl (here _ _)) as EE;
 assert (FM:derives G (mapped (up_parameters 1 P) (atom GEmpty) (up 1 F))) by
 (eapply ArithmeticCheckerFacts.two_equal;[apply symmetry;exact EE|apply eq_reflexivity|relax PF]);
 pose proof (ArithmeticEnvironmentShiftValues.empty_value G (raw_bound (up_parameters 1 P)) (syntax_table (up_parameters 1 P)) (Succ (syntax_bound (up_parameters 1 P))) (raw_table (up_parameters 1 P)) (up 1 F) (environment_model G (up_parameters 1 P) (under _ _ _ PM)) FM) as EF end.
 eapply output_equal;[exact EN|exact EL|apply symmetry;exact EF|].
 eapply ArithmeticHereditaryConstructors.scope_empty;[apply environment_model;relax PM|].
 eapply head_equal;[apply symmetry;exact EN|apply symmetry;exact EL|exact EF|relax PC].
Defined.
Definition extension_branch G P E n l F (HM:derives G (models P))
 (HP:derives G (before (property P) E)) (HF:derives G (mapped P E F))
 (HC:derives G (Le (head n l F) (raw_bound P))) :
 branch ArithmeticHereditaryProgram.scope_extension G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) (output P n l F).
Proof.
 pose proof (push 4 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 4 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 4 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite mapped_rename in PHF.
 pose proof (push 4 (raw_bound P) G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite head_rename in PHC.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E])::context 4 (raw_bound P) G) (raise 4 (output P n l F))).
 unfold raise;rewrite output_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 1 eq_refl (here _ _)) as EL;
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 2 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
 pose proof (external_premise G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) 0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HV end.
 cbn [nth] in EN,EL,EE.

 eapply output_equal;[exact EN|exact EL|apply eq_reflexivity|].
 eapply node_result;[relax PHM| |exact HS|exact HV| |].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact EE|apply first_bound]].
 - eapply ArithmeticCheckerFacts.two_equal;[apply symmetry;exact EE|apply eq_reflexivity|relax PHF].
 - eapply head_equal;[apply symmetry;exact EN|apply symmetry;exact EL|apply eq_reflexivity|relax PHC].
Defined.
End ArithmeticEnvironmentMapScopeSteps.
