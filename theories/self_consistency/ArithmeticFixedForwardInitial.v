(** Fixed helper models and bounded raw/code/work state for forward iteration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardSyntax ArithmeticFixedForwardModelLift ArithmeticBoundedTermNodes ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDomainDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticNormalStepProgram.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInvariant ArithmeticTermNodesTotality ArithmeticTermNodesSyntax ArithmeticStandardRecoveryCapacity ArithmeticRawNormalRecovery ArithmeticStandardChainSyntax ArithmeticCallEnvelope ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticScopeModelRecovery ArithmeticCallSyntax ArithmeticFixedForwardIteration.
Module ArithmeticFixedForwardInitial.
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
Import ArithmeticFixedForwardBudget.ArithmeticFixedForwardBudget.
Import ArithmeticFixedForwardSyntax.ArithmeticFixedForwardSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticFixedForwardInvariant.ArithmeticFixedForwardInvariant.
Definition count_entry G C H t (HT:derives G (ArithmeticTermNodesSyntax.result C H t)) : derives G (ArithmeticBoundedTermNodes.entry C H t t).
Proof. unfold ArithmeticTermNodesSyntax.result in HT;eapply ex_elim;[exact HT|].
 unfold shift_formula;rewrite ArithmeticBoundedTermNodes.entry_rename.
 eapply ArithmeticBoundedTermNodes.introduce;[eapply and_left;apply here|do 2 eapply and_right;apply here]. Defined.
Definition initial_entry G f t (HC:derives G (conditions f))
 (SC:derives G (fact (f 7) (Succ (original (f 0) (f 1) (f 2))) Scope [f 13;t]))
 (HT:derives G (Le t (f 0))) : derives G (entry f Zero t).
Proof. pose proof (models G f HC) as HM;apply and_intro.
 - eapply ArithmeticBoundedTermNodes.enlarge.
   + eapply transitive;[exact HT|].
     eapply right_equality;[apply symmetry,ArithmeticQuadraticEnvelope.initial|apply forget_successor,ArithmeticExponentLaws.lower].
   + apply count_entry;exact (ArithmeticTermNodesTotality.total G (original (f 0) (f 1) (f 2)) (f 7) (counts (f 0) (f 1) (f 2)) (f 12) (f 13) t
     (ArithmeticFixedForwardModels.original_model G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) HM) (ArithmeticFixedForwardModels.count_model G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) HM) (counts_total G (f 0) (f 1) (f 2)) SC).
 - apply and_intro;[exact SC|].
   eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.initial|].
   eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HT|apply forget_successor,ArithmeticExponentLaws.lower].
Defined.
Definition initial_scope G f B0 R0 t (HC:derives G (conditions f))
 (MR:derives G (model B0 R0 (Succ B0)))
 (SC:derives G (fact R0 (Succ B0) Scope [f 13;t])) (HT:derives G (Le t (f 0))) : derives G (fact (f 7) (Succ (original (f 0) (f 1) (f 2))) Scope [f 13;t]).
Proof. eapply (ArithmeticScopeModelRecovery.recover G B0 R0 (original (f 0) (f 1) (f 2)) (f 7) (scope_query (f 0) (f 1)) (f 13) t);
 [exact MR|exact (ArithmeticFixedForwardModels.original_model G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (models G f HC))| |exact SC|].
 - eapply transitive;[apply scope_cover|apply common_original].
 - apply scope_head_bound;[exact (context_raw G f HC)|eapply transitive;[exact HT|apply seed_raw]].
Defined.
Definition initial_path G f B0 R0 N0 H0 S0 t j u
 (HC:derives G (conditions f))
 (MC:derives G (ArithmeticStandardChainSyntax.common B0 R0 N0 H0 S0))
 (SC:derives G (fact R0 (Succ B0) Scope [f 13;t]))
 (HF:derives G (ArithmeticStandardProgram.fact B0 S0 (f 13) t j u))
 (HT:derives G (Le t (f 0))) (HJ:derives G (Le j (domain f))) :
 derives G (And (fact (f 3) (Succ (common (f 0) (f 1) (f 2))) Scope [f 13;u]) (ArithmeticStandardProgram.fact (common (f 0) (f 1) (f 2)) (f 6) (f 13) t j u)).
Proof. pose proof (ArithmeticFixedForwardModels.main G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (models G f HC)) as MA.
 eapply and_right;eapply (ArithmeticStandardRecoveryCapacity.recover G B0 R0 B0 N0 B0 H0 B0 S0 (common (f 0) (f 1) (f 2)) (f 3) (f 4) (f 5) (f 6) (f 13) t j u).
 - exact (ArithmeticStandardChainSyntax.original G _ _ _ _ R0 N0 H0 S0 MC).
 - exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ R0 N0 H0 S0 MC).
 - exact (ArithmeticStandardChainSyntax.head G _ _ _ _ R0 N0 H0 S0 MC).
 - exact (ArithmeticStandardChainSyntax.standard G _ _ _ _ R0 N0 H0 S0 MC).
 - exact SC.
 - exact HF.
 - exact (ArithmeticStandardChainSyntax.original G _ _ _ _ (f 3) (f 4) (f 5) (f 6) MA).
 - exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ (f 3) (f 4) (f 5) (f 6) MA).
 - exact (ArithmeticStandardChainSyntax.head G _ _ _ _ (f 3) (f 4) (f 5) (f 6) MA).
 - exact (ArithmeticStandardChainSyntax.standard G _ _ _ _ (f 3) (f 4) (f 5) (f 6) MA).
 - apply standard_cover;[exact (context_field G f HC)| |exact HJ].
   eapply transitive;[exact HT|eapply transitive;[apply seed_raw|apply raw_fields]].
Defined.
Definition initialize G f B0 R0 N0 H0 S0 t u
 (HC:derives G (conditions f))
 (HF:derives G (ArithmeticForwardState.state B0 R0 N0 H0 S0 (f 13) t (f 1) (f 14) (f 2) u))
 (SC:derives G (fact R0 (Succ B0) Scope [f 13;t]))
 (HT:derives G (Le t (f 0))) (HU:derives G (Le u (f 0))) : derives G (state f (f 1) t u Zero (f 2)).
Proof.
 pose proof (models G f HC) as HM.
 pose proof (ArithmeticForwardState.models G B0 R0 N0 H0 S0 (f 13) t (f 1) (f 14) (f 2) u HF) as MC.
 pose proof (ArithmeticStandardChainSyntax.original G _ _ _ _ R0 N0 H0 S0 MC) as MR.
 pose proof (ArithmeticFixedForwardModels.main G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) HM) as MA.
 pose proof (ArithmeticForwardState.scope G B0 R0 N0 H0 S0 (f 13) t (f 1) (f 14) (f 2) u HF) as SU.
 pose proof (initial_path G f B0 R0 N0 H0 S0 t (f 1) (f 14) HC MC SC
 (ArithmeticForwardState.normal_path G B0 R0 N0 H0 S0 (f 13) t (f 1) (f 14) (f 2) u HF) HT (count_fields G (f 0) (f 1) (f 2))) as NC.
 assert (JW:derives G (Le (f 2) (ArithmeticAffineIterationEnvelope.value (raw (f 0) (f 1)) (f 2) Zero))) by apply ArithmeticAffineIterationEnvelope.initial.
 pose proof (initial_path G f B0 R0 N0 H0 S0 t (f 2) u HC MC SC
 (ArithmeticForwardState.other_path G B0 R0 N0 H0 S0 (f 13) t (f 1) (f 14) (f 2) u HF) HT (work_field G f Zero (f 2) (ArithmeticOrderDeductions.zero G _) JW)) as NU.
 unfold state;apply and_intro;[exact (initial_entry G f t HC (initial_scope G f B0 R0 t HC MR SC HT) HT)|].
 apply and_intro;[exact (initial_entry G f u HC (initial_scope G f B0 R0 u HC MR SU HU) HU)|].
 apply and_intro;[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]|].
 apply and_intro;[exact JW|].
 unfold ArithmeticForwardState.state;apply and_intro;[exact MA|].
 apply and_intro;[eapply and_left;exact NU|].
 apply and_intro;[eapply and_right;exact NC|apply and_intro;[eapply and_right;exact NU|]].
 eapply (ArithmeticRawNormalRecovery.recover G true B0 R0 (Succ B0) N0 (common (f 0) (f 1) (f 2)) (f 3) (common (f 0) (f 1) (f 2)) (f 4) (scope_query (f 0) (f 1)) (f 13) (f 14)).
 - exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ R0 N0 H0 S0 MC).
 - exact (ArithmeticStandardChainSyntax.original G _ _ _ _ (f 3) (f 4) (f 5) (f 6) MA).
 - exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ (f 3) (f 4) (f 5) (f 6) MA).
 - apply normal_cover.
 - exact (ArithmeticForwardState.normal_target G B0 R0 N0 H0 S0 (f 13) t (f 1) (f 14) (f 2) u HF).
 - eapply and_left;exact NC.
 - apply scope_head_bound;[exact (context_raw G f HC)|eapply transitive;[exact (endpoint_bound G f HC)|apply seed_raw]].
Defined.
Definition run G f B0 R0 N0 H0 S0 t u
 (HC:derives G (conditions f))
 (HF:derives G (ArithmeticForwardState.state B0 R0 N0 H0 S0 (f 13) t (f 1) (f 14) (f 2) u))
 (SC:derives G (fact R0 (Succ B0) Scope [f 13;t]))
 (HT:derives G (Le t (f 0))) (HU:derives G (Le u (f 0))) : derives G (result f (f 1) u).
Proof. exact (ArithmeticFixedForwardIteration.run G f (f 1) t u Zero (f 2) HC (initialize G f B0 R0 N0 H0 S0 t u HC HF SC HT HU)). Defined.
End ArithmeticFixedForwardInitial.
Print Assumptions ArithmeticFixedForwardInitial.initialize.
Print Assumptions ArithmeticFixedForwardInitial.run.
