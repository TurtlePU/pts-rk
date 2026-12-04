(** One bounded target-code induction carries original Scope/code bounds and fixed-model Standard recovery. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoverySyntax ArithmeticNormalNodeEnvelope ArithmeticSubstitutionCodeSetup ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticHeadPathHistorySyntax ArithmeticStandardBounds ArithmeticTreeCodes.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryConditions ArithmeticTermNodesPositive ArithmeticOffsetHeadEnvelope ArithmeticOffsetHistoryEnvelope ArithmeticBoundedTermNodes ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticAffineIterationEnvelope ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticPairEnvelope ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryBudget ArithmeticBinaryConstructors ArithmeticHeadBranchCounts ArithmeticStandardCodeEnvelope ArithmeticScopeConstructors ArithmeticStandardConstructors ArithmeticAdditionAssociativity ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticClauseAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryChildren StructuralCodes.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryValues ArithmeticStandardZero ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions.
Module ArithmeticStandardRecoverySteps.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticStandardRecoverySyntax.ArithmeticStandardRecoverySyntax.
Import ArithmeticStandardRecoveryConditions.ArithmeticStandardRecoveryConditions.
Import ArithmeticStandardRecoveryBudget.ArithmeticStandardRecoveryBudget ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import StructuralCodes ArithmeticStandardRecoveryChildren.ArithmeticStandardRecoveryChildren.
Import ArithmeticStandardRecoveryValues.ArithmeticStandardRecoveryValues ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition rule kind:=ArithmeticStandardProgram.binary_rule (tag kind) (match kind with AppNode=>false|_=>true end).
Lemma rule_size kind : local_count (body (rule kind))=9.
Proof. apply ArithmeticStandardZero.binary_size. Qed.
Definition leaf_branch G (variable:bool) f u n t j a p q
 (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q)) :
 branch (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) G (f 10) (f 5) (Succ (f 4)) (f 11) (Succ (f 10))
 (ArithmeticStandardProgram.query n t j u) (output f u n t j a q).
Proof.
 pose proof (push 4 (f 10) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 4 (f 10) G _ HS) as PS;unfold raise in PS;rewrite state_rename in PS.
 unfold branch;rewrite ArithmeticStandardZero.leaf_size;unfold raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (external_premise C (ArithmeticStandardProgram.leaf (if variable then TVar else TSort)) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;unary (if variable then TVar else TSort) (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardZero.leaf_size in EN,ET,EJ,EU,PATH.
 eapply transport_output;[exact EU|].
 eapply (leaf_value _ variable (fun z=>up 4 (f z)) (up 4 n) (up 4 t) (up 4 j) (up 4 a) (up 4 p) (up 4 q) (Var 3));
 [apply under;exact PC|apply under;exact PS|].
 eapply ArithmeticFactTransport.transport;[|exact PATH].
 split;[exact EN|split;[exact ET|split;[exact EJ|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_branch G kind f u n t j a p q
 (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q))
 (IH:derives G (before (property f) u)) :
 branch (rule kind) G (f 10) (f 5) (Succ (f 4)) (f 11) (Succ (f 10))
 (ArithmeticStandardProgram.query n t j u) (output f u n t j a q).
Proof.
 pose proof (push 9 (f 10) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 9 (f 10) G _ HS) as PS;unfold raise in PS;rewrite state_rename in PS.
 pose proof (push 9 (f 10) G _ IH) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 unfold branch;rewrite rule_size;unfold raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (rule kind) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag kind) (Var 7) (Var 8)] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (rule kind) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag kind) (Var 7) (Var 8)] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (rule kind) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag kind) (Var 7) (Var 8)] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (rule kind) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag kind) (Var 7) (Var 8)] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (rule kind) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 5;Var 3;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as LEFT;
 pose proof (recursive_premise C (rule kind) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) (ArithmeticStandardProgram.query n t j u) 1 Context [next kind (Var 0);Var 6;Var 4;Var 8] ltac:(cbn;lia) ltac:(destruct kind;reflexivity) (here _ _)) as RIGHT;
 pose proof (external_premise C (rule kind) (f 5) (Succ (f 4)) (f 11) (Succ (f 10)) (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;binary (tag kind) (Var 5) (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite rule_size in EN,ET,EJ,EU,LEFT,RIGHT,PATH.
 eapply transport_output;[exact EU|].
 eapply (node_value _ kind (fun z=>up 9 (f z)) (up 9 u) (up 9 n) (up 9 t) (up 9 j) (up 9 a) (up 9 p) (up 9 q) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7) (Var 8));
 [apply under;exact PC|apply under;exact PS|exact EJ| | | |apply under;exact PI| |].
 - eapply ArithmeticFactTransport.transport;[|exact PATH].
   split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticStandardBounds.transport;
   [exact EN|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact LEFT].
 - eapply ArithmeticStandardBounds.transport;
   [apply next_equal;exact EN|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact RIGHT].
 - eapply right_equality;[exact EU|apply first_bound].
 - eapply right_equality;[exact EU|apply second_bound].
Defined.
End ArithmeticStandardRecoverySteps.
Print Assumptions ArithmeticStandardRecoverySteps.leaf_branch.
Print Assumptions ArithmeticStandardRecoverySteps.node_branch.
