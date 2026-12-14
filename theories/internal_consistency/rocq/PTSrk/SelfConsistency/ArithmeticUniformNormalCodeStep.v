(** A fixed code reserve supports a normal step, including reconstruction
    of its output Scope in the same original model. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSubstitutionCodeEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeBeta ArithmeticOriginalStepCodeNodes ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSteps.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepProgram.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeEnvelope ArithmeticNormalStepProgram ArithmeticNormalOriginal.
From PTSrk.SelfConsistency Require Import ArithmeticNormalStepCodeEnvelope ArithmeticAffineIterationEnvelope ArithmeticFixedNormalStepScope ArithmeticScopeModelRecovery ArithmeticWeakTargetCodeSetup.
Module ArithmeticUniformNormalCodeStep.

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

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticOriginalStepCodeSetup.ArithmeticOriginalStepCodeSetup.
Import ArithmeticOriginalStepCodeSyntax.ArithmeticOriginalStepCodeSyntax.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticOriginalStepCodeSteps.ArithmeticOriginalStepCodeSteps.
Definition rate K S:=Mul (ArithmeticReplacementCodeBudget.rate (cost K S)) S.
Definition value K S e i:=ArithmeticAffineIterationEnvelope.value (rate K S) e i.
Lemma rate_rename K S rho : rename_term rho (rate K S)=rate (rename_term rho K) (rename_term rho S).
Proof. reflexivity. Qed.
Lemma value_rename K S e i rho : rename_term rho (value K S e i)=
 value (rename_term rho K) (rename_term rho S) (rename_term rho e) (rename_term rho i).
Proof. reflexivity. Qed.
Lemma value_subst K S e i sigma : subst_term sigma (value K S e i)=
 value (subst_term sigma K) (subst_term sigma S) (subst_term sigma e) (subst_term sigma i).
Proof. reflexivity. Qed.
Definition models B R N T V Q C H K S A:=And (ArithmeticSubstitutionCodeSetup.models B R C H K S A)
 (And (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N))
 (And (ArithmeticNormalStepProgram.model V T (Succ N) Q)
 (Le (ArithmeticScopeModelRecovery.capacity (scope_head K A)) B))).
Lemma models_rename B R N T V Q C H K S A rho : rename_formula rho (models B R N T V Q C H K S A)=
 models (rename_term rho B) (rename_term rho R) (rename_term rho N) (rename_term rho T)
 (rename_term rho V) (rename_term rho Q) (rename_term rho C) (rename_term rho H)
 (rename_term rho K) (rename_term rho S) (rename_term rho A).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticSubstitutionCodeSetup.models_rename,
 ArithmeticNormalizedFacts.model_rename,ArithmeticNormalStepProgram.model_rename,
 ArithmeticScopeModelRecovery.capacity_rename,scope_head_rename;reflexivity. Qed.
Definition entry B R K S e i n t:=And (fact R (Succ B) Scope [n;t]) (envelope (value K S e i) t).
Lemma entry_rename B R K S e i n t rho : rename_formula rho (entry B R K S e i n t)=
 entry (rename_term rho B) (rename_term rho R) (rename_term rho K) (rename_term rho S)
 (rename_term rho e) (rename_term rho i) (rename_term rho n) (rename_term rho t).
Proof. unfold entry;cbn [rename_formula];rewrite fact_rename,envelope_rename,value_rename;reflexivity. Qed.
Lemma entry_subst B R K S e i n t sigma : subst_formula sigma (entry B R K S e i n t)=
 entry (subst_term sigma B) (subst_term sigma R) (subst_term sigma K) (subst_term sigma S)
 (subst_term sigma e) (subst_term sigma i) (subst_term sigma n) (subst_term sigma t).
Proof. unfold entry;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma entry_bounded B R K S e i n t : bounded (entry B R K S e i n t).
Proof. apply bounded_and;[apply fact_bounded|constructor]. Qed.
Definition entry_transport G B R K S e i n t u (HE:derives G (Eq t u))
 (HT:derives G (entry B R K S e i n t)) : derives G (entry B R K S e i n u).
Proof.
 pose proof (eq_subst G t u (entry (shift_term B) (shift_term R) (shift_term K) (shift_term S)
 (shift_term e) (shift_term i) (shift_term n) (Var 0))) as DX.
 unfold inst in DX;rewrite !entry_subst,!instantiate_shift_term in DX;cbn [subst_term replace_zero] in DX;exact (DX HE HT).
Defined.
Definition with_count G B R N T V Q C H K S e i j n t u s
 (HM:derives G (models B R N T V Q C H K S (value K S e j)))
 (HJ:derives G (Le (Succ i) j)) (HN:derives G (Le (Add n S) K))
 (HT:derives G (ArithmeticTermNodesProgram.fact C H t s)) (HB:derives G (Le s S))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HE:derives G (entry B R K S e i n t)) : derives G (entry B R K S e (Succ i) n u).
Proof.
 pose proof (and_left _ _ _ HM) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ HM)) as MN.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HM))) as MQ.
 assert (EB:derives G (Le (budget K S (value K S e i) s) (value K S e (Succ i)))).
 { eapply transitive;[apply ArithmeticWeakTargetCodeSetup.budget_monotone;[apply reflexive|exact HB]|apply ArithmeticAffineIterationEnvelope.step]. }
 assert (EC:derives G (Le (value K S e (Succ i)) (value K S e j)))
 by (apply ArithmeticAffineIterationEnvelope.monotone;exact HJ).
 assert (EU:derives G (envelope (value K S e (Succ i)) u)).
 { eapply enlarge;[exact EB|].
 eapply (ArithmeticNormalStepCodeEnvelope.bounded G B R N T V Q C H K S (value K S e j) n t u s (value K S e i));
 [exact MR|exact MN|exact MQ|exact HT|eapply and_left;exact HE|exact HF| |exact HB|eapply transitive;[exact EB|exact EC]|eapply and_right;exact HE].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact HB|exact HN]. }
 apply and_intro;[|exact EU].
 eapply (ArithmeticFixedNormalStepScope.preserve G B R N T V Q B R (scope_head K (value K S e j)) n t u);
 [eapply and_left;exact MR|exact MN|exact MQ|eapply and_left;exact MR|do 3 eapply and_right;exact HM|eapply and_left;exact HE|exact HF|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;
 [eapply transitive;[apply extend_right|exact HN]|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive].
 eapply transitive;[apply extend_right|].
 eapply enlarge;[exact EC|exact EU].
Defined.
Definition step G B R N T V Q C H K S e i j n t u
 (HM:derives G (models B R N T V Q C H K S (value K S e j)))
 (HJ:derives G (Le (Succ i) j)) (HN:derives G (Le (Add n S) K))
 (HT:derives G (ArithmeticBoundedTermNodes.entry C H S t))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HE:derives G (entry B R K S e i n t)) : derives G (entry B R K S e (Succ i) n u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename,value_rename in PM.
 pose proof (renaming _ _ Datatypes.S HJ) as PJ;cbn [rename_formula rename_term] in PJ.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula rename_term] in PN.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticNormalStepProgram.fact_rename in PF.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite entry_rename in PE.
 eapply ex_elim;[exact HT|];unfold shift_formula;rewrite entry_rename;cbn [rename_term].
 eapply (with_count _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term V)
 (shift_term Q) (shift_term C) (shift_term H) (shift_term K) (shift_term S) (shift_term e)
 (shift_term i) (shift_term j) (shift_term n) (shift_term t) (shift_term u) (Var 0));
 [relax PM|relax PJ|relax PN|eapply and_right;apply here|eapply and_left;apply here|relax PF|relax PE].
Defined.
End ArithmeticUniformNormalCodeStep.
Print Assumptions ArithmeticUniformNormalCodeStep.step.
