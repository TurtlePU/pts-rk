(** A successful readback of a sort exposes its original scope and its decoded natural index; auxiliary raw typing is unnecessary. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticRigidReadback ArithmeticTypedSourcePackets.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedInversion ArithmeticConstructorInversion ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticTypingInversion ArithmeticTreeDeductions.
Module ArithmeticReadbackSortGrade.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets.

Definition has_grade P g:=BEx (syntax_bound P)
 (nat_value (rename_parameters S P) (shift_term g) (Var 0)).
Lemma has_grade_rename P g f : rename_formula f (has_grade P g)=has_grade (rename_parameters f P) (rename_term f g).
Proof. unfold has_grade,BEx,nat_value;cbn [rename_formula];rewrite fact_rename;cbn [rename_term map];change (syntax_table (rename_parameters S P)) with (shift_term (syntax_table P));change (syntax_bound (rename_parameters S P)) with (shift_term (syntax_bound P));rewrite !rename_shift;reflexivity. Qed.

Definition scoped G P n g (M:derives G (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))))
 (H:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;sort g])) : derives G (has_grade P g).
Proof.
 eapply ArithmeticHornCases.run;[|eapply (ArithmeticConstructorInversion.scope_invert _ TSort);[exact M|exact H]].
 split;[|exact tt]. unfold branch,raise;rewrite has_grade_rename.
 match goal with |-derives (?B::?J) _=>
 pose proof (argument _ scope_sort (syntax_table P) (Succ (syntax_bound P)) Scope [Var 0;sort (Var 1)] [n;sort g] 1 eq_refl (here J B)) as E;
 pose proof (ArithmeticScopeClauseViews.leaf_natural _ false (syntax_table P) (Succ (syntax_bound P)) (invoke Scope [n;sort g]) (here J B)) as F end.
 cbn [nth] in E;unfold up,sort in E;rewrite ArithmeticArgumentPruning.unary_rename in E.
 apply (ex_intro _ _ (Var 2));unfold inst;cbn [subst_formula subst_term];unfold nat_value;rewrite fact_subst;cbn [map].
 change (syntax_table (rename_parameters S _)) with (shift_term (syntax_table (up_parameters 3 P)));
 change (syntax_bound (rename_parameters S _)) with (shift_term (syntax_bound (up_parameters 3 P)));cbn [subst_term];rewrite !instantiate_shift_term.
 apply and_intro;[apply reflects;exact (field_bound _ _ _ _ _ 1 F)|].
 eapply two_equal;[eapply ArithmeticTreeDeductions.unary_injective;exact E|apply eq_reflexivity|exact F].
Defined.
Definition atomic G P n g d u (M:derives G (conditions P))
 (H:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadA [n;sort g;d;u])) : derives G (has_grade P g).
Proof.
 pose proof (push 2 (normal_bound P) G _ (original_model _ _ M)) as K;unfold raise in K;rewrite model_rename in K.
 eapply ArithmeticRelativeHornCases.run;[|eapply (ArithmeticNormalizedInversion.atomic_invert _ TSort);[exact (normal_model _ _ M)|exact H]].
 split;[|exact tt]. unfold ArithmeticRelativeHornCases.branch,raise;rewrite has_grade_rename.
 pose (r:=ArithmeticNormalizedProgram.read_sort).
 pose (q:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [n;sort g;d;u]).
 pose (xs:=[Var 0;sort (Var 1);atom TSort;sort (Var 1)]).
 match goal with |- derives (?B::?J) _=>
 pose proof (ArithmeticRelativeHornArguments.argument _ r (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) xs [n;sort g;d;u] 1 eq_refl (here J B)) as E;
 pose proof (ArithmeticRelativeHornArguments.external_premise _ r (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 q 0 Scope [Var 0;sort (Var 1)] ltac:(cbn;lia) eq_refl (here J B)) as F end.
 cbn [nth xs] in E;unfold up,sort in E;rewrite ArithmeticArgumentPruning.unary_rename in E.
 eapply (scoped _ _ (Var 0));[apply under;exact K|].
 eapply two_equal;[apply eq_reflexivity|exact E|exact F].
Defined.
Theorem from_read G P n g d u (M:derives G (conditions P)) (H:derives G (read P n (sort g) d u)) : derives G (has_grade P g).
Proof.
 eapply (ArithmeticRigidReadback.cases _ TSort);[discriminate|reflexivity| |exact (normal_model _ _ M)|exact H].
 pose proof (push 4 (normal_bound P) G _ M) as K;unfold raise in K;rewrite conditions_rename in K.
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite has_grade_rename.
 pose (r:=ArithmeticNormalizedProgram.read_atomic).
 pose (q:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [n;sort g;d;u]).
 pose (xs:=[Var 0;Var 1;unary CVar (Var 2);Var 3]).
 match goal with |- derives (?B::?J) _=>
 pose proof (ArithmeticRelativeHornArguments.argument _ r (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) xs [n;sort g;d;u] 1 eq_refl (here J B)) as E;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ r (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 q 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here J B)) as F end.
 cbn [nth] in E;unfold up,sort in E;rewrite ArithmeticArgumentPruning.unary_rename in E.
 eapply (atomic _ _ (Var 0) _ (Var 2) (Var 3));[apply under;exact K|].
 eapply ArithmeticFactTransport.transport;[|exact F];split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticReadbackSortGrade.
Print Assumptions ArithmeticReadbackSortGrade.from_read.
