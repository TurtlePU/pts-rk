(** A single fixed counting carrier supports the elementary node envelope
    through every actual normal step below the supplied length budget. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodes ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackMassDegree.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetNodesSyntax ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepNodeSyntax
 ArithmeticOriginalStepProgram ArithmeticWeakTargetNodeValues
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepNodes
 ArithmeticNormalStepProgram ArithmeticNormalOriginal ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticNormalStepNodes ArithmeticQuadraticEnvelope.
Module ArithmeticNormalNodeEnvelope.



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

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticWeakTargetNodesSyntax.ArithmeticWeakTargetNodesSyntax.
Import ArithmeticOriginalStepNodeSyntax.ArithmeticOriginalStepNodeSyntax
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition models B R N T V Q C H K:=And (model B R (Succ B))
 (And (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N))
 (And (ArithmeticNormalStepProgram.model V T (Succ N) Q)
 (And (ArithmeticTermNodesProgram.model C H) (capacity B V C K)))).
Lemma models_rename B R N T V Q C H K rho : rename_formula rho (models B R N T V Q C H K)=
 models (rename_term rho B) (rename_term rho R) (rename_term rho N) (rename_term rho T)
 (rename_term rho V) (rename_term rho Q) (rename_term rho C) (rename_term rho H) (rename_term rho K).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,
 ArithmeticNormalStepProgram.model_rename,ArithmeticTermNodesProgram.model_rename,capacity_rename;reflexivity. Qed.
Definition entry C H b i t:=ArithmeticBoundedTermNodes.entry C H (ArithmeticQuadraticEnvelope.value b i) t.
Lemma entry_rename C H b i t rho : rename_formula rho (entry C H b i t)=
 entry (rename_term rho C) (rename_term rho H) (rename_term rho b) (rename_term rho i) (rename_term rho t).
Proof. unfold entry;rewrite ArithmeticBoundedTermNodes.entry_rename,ArithmeticQuadraticEnvelope.value_rename;reflexivity. Qed.
Lemma entry_subst C H b i t sigma : subst_formula sigma (entry C H b i t)=
 entry (subst_term sigma C) (subst_term sigma H) (subst_term sigma b) (subst_term sigma i) (subst_term sigma t).
Proof. unfold entry;rewrite ArithmeticBoundedTermNodes.entry_subst,ArithmeticQuadraticEnvelope.value_subst;reflexivity. Qed.
Lemma entry_bounded C H b i t : bounded (entry C H b i t).
Proof. apply ArithmeticBoundedTermNodes.entry_bounded. Qed.
Definition with_count G B R N T V Q C H b i j n t u s
 (HM:derives G (models B R N T V Q C H (ArithmeticQuadraticEnvelope.value b j)))
 (HI:derives G (Le (Succ i) j))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HS:derives G (Le s (ArithmeticQuadraticEnvelope.value b i)))
 (HT:derives G (count C H t s)) : derives G (entry C H b (Succ i) u).
Proof.
 assert (BS:derives G (Le (square s) (ArithmeticQuadraticEnvelope.value b (Succ i)))).
 { apply ArithmeticQuadraticEnvelope.step with (x:=s);[exact HS|apply reflexive]. }
 eapply ArithmeticBoundedTermNodes.enlarge;[exact BS|].
 eapply (ArithmeticNormalStepNodes.bounded G B R N T V Q C H
 (ArithmeticQuadraticEnvelope.value b j) n t u s).
 - eapply and_left;exact HM.
 - eapply and_left;eapply and_right;exact HM.
 - eapply and_left;do 2 eapply and_right;exact HM.
 - eapply and_left;do 3 eapply and_right;exact HM.
 - do 4 eapply and_right;exact HM.
 - exact HT.
 - exact HF.
 - eapply transitive;[exact BS|apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|exact HI]].
Defined.
Definition step G B R N T V Q C H b i j n t u
 (HM:derives G (models B R N T V Q C H (ArithmeticQuadraticEnvelope.value b j)))
 (HI:derives G (Le (Succ i) j))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HT:derives G (entry C H b i t)) : derives G (entry C H b (Succ i) u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename,ArithmeticQuadraticEnvelope.value_rename in PM.
 pose proof (renaming _ _ Datatypes.S HI) as PI;cbn [rename_formula rename_term] in PI.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticNormalStepProgram.fact_rename in PF.
 unfold entry,ArithmeticBoundedTermNodes.entry in HT;eapply ex_elim;[exact HT|].
 unfold shift_formula;rewrite entry_rename;cbn [rename_term].
 eapply (with_count _ (shift_term B) (shift_term R) (shift_term N) (shift_term T)
 (shift_term V) (shift_term Q) (shift_term C) (shift_term H) (shift_term b) (shift_term i)
 (shift_term j) (shift_term n) (shift_term t) (shift_term u) (Var 0));[relax PM|relax PI|relax PF| |].
 - unfold shift_term;rewrite <-ArithmeticQuadraticEnvelope.value_rename;eapply and_left;apply here.
 - eapply and_right;apply here.
Defined.
Definition elementary G C H b i t (HT:derives G (entry C H b i t)) :
 derives G (ArithmeticBoundedTermNodes.entry C H (Exp (Exp (Add b i))) t).
Proof. eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticQuadraticEnvelope.elementary_bound|exact HT]. Defined.
End ArithmeticNormalNodeEnvelope.
Print Assumptions ArithmeticNormalNodeEnvelope.step.
Print Assumptions ArithmeticNormalNodeEnvelope.elementary.
