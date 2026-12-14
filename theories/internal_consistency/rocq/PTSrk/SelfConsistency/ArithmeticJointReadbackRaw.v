(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassPositive ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticReadbackMassConstructors ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve
 ArithmeticWeakTargetCodeSetup ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticWeakTargetCodeEnvelope ArithmeticJointReadbackAtomic ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackUpdates ArithmeticEnvironmentNodesMonotone
 ArithmeticUniformRawTransfer ArithmeticReplacementCodeEnvelope ArithmeticReplacementCodeSyntax
 ArithmeticReplacementCodeReserves ArithmeticShiftNodesSyntax ArithmeticReplacementNodesSyntax.
Module ArithmeticJointReadbackRaw.
Import ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Import ArithmeticJointReadbackRanges.ArithmeticJointReadbackRanges.

Import ArithmeticJointReadbackUpdates.ArithmeticJointReadbackUpdates.

Definition worker_frame P b:=ArithmeticReplacementCodeSetup.worker (environment_frame P b) (raw_table P).
Definition worker_conditions G P (HM:derives G (conditions P)) :
 derives G (ArithmeticEnvironmentNodesSetup.conditions (worker_frame P (nodes P))).
Proof. exact (ArithmeticReplacementCodeSetup.worker_models G _ _ _ _ _ (raw_models G P HM)). Defined.
Definition narrow G P b (HM:derives G (conditions P))
 (HP:derives G (Le (Succ Zero) b)) (HB:derives G (Le b (nodes P))) :
 derives G (ArithmeticEnvironmentNodesSetup.conditions (worker_frame P b)).
Proof.
 pose proof (worker_conditions G P HM) as WM.
 apply and_intro;[exact (original_model G P HM)|].
 apply and_intro;[exact (raw_model G P HM)|].
 apply and_intro;[exact (node_model G P HM)|].
 apply and_intro;[exact (ArithmeticEnvironmentNodesSetup.list_model G _ WM)|].
 apply and_intro.
 - eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[exact HB|apply reflexive]|exact (ArithmeticEnvironmentNodesSetup.list_capacity G _ WM)].
 - apply and_intro;[|exact HP].
   eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact HB]|exact (ArithmeticEnvironmentNodesSetup.node_capacity G _ WM)].
Defined.
Definition list_enlarge G P b d E (HM:derives G (conditions P))
 (BD:derives G (Le b d)) (BS:derives G (Le d (nodes P))) (BE:derives G (Le E (map_bound P)))
 (HL:derives G (ArithmeticEnvironmentNodesProgram.fact (list_bound P) (list_table P) b E)) :
 derives G (ArithmeticEnvironmentNodesProgram.fact (list_bound P) (list_table P) d E).
Proof.
 pose proof (worker_conditions G P HM) as WM.
 eapply ArithmeticEnvironmentNodesMonotone.enlarge;
 [exact (ArithmeticEnvironmentNodesSetup.list_model G _ WM)|exact BD|exact HL|].
 eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[exact BS|exact BE]|exact (ArithmeticEnvironmentNodesSetup.list_capacity G _ WM)].
Defined.
Definition raw_syntax_bound G P (HM:derives G (conditions P)) : derives G (Le (map_bound P) (syntax_bound P)).
Proof. eapply transitive;[exact (call_field G Scope [map_bound P;map_bound P] 0)|].
 exact (ArithmeticReplacementCodeSetup.syntax_capacity G _ _ _ _ _ (raw_models G P HM)). Defined.
Definition raw_total G P n k E t
 (HM:derives G (conditions P)) (HE:derives G (scoped P n k E)) (HT:derives G (scope P k t))
 (BN:derives G (Le n (context_limit P))) (BK:derives G (Le k (context_limit P)))
 (BE:derives G (Le E (Exp (code_log P)))) (BT:derives G (Le t (Exp (code_log P)))) : derives G
 (ArithmeticUniformRawTransfer.certificate (syntax_bound P) (syntax_table P) (map_bound P) (raw_table P) n E t).
Proof.
 eapply (ArithmeticUniformRawTransfer.total G (syntax_bound P) (syntax_table P) (map_bound P) (map_table P)
 (Add (Exp (code_log P)) (Add (context_limit P) (context_limit P)))).
 - apply and_intro;[exact (original_model G P HM)|].
   apply and_intro;[exact (environment_model G P HM)|].
   apply and_intro;[exact HE|apply and_intro;[exact HT|]].
   apply and_intro;[eapply transitive;[exact BN|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]|].
   apply and_intro;[eapply transitive;[exact BK|eapply transitive;apply ArithmeticDigitBounds.extend_left]|].
   apply and_intro;[eapply transitive;[exact BE|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact BT|apply ArithmeticAdditionCancellation.extend_right]].
 - exact (original_model G P HM).
 - exact (raw_model G P HM).
 - eapply transitive;[exact (raw_capacity G P HM)|exact (raw_syntax_bound G P HM)].
 - exact (raw_capacity G P HM).
Defined.
Definition raw_exponent P a e:=ArithmeticReplacementCodeBudget.budget (raw_cost P) e (Exp a).
Lemma raw_exponent_rename P a e rho : rename_term rho (raw_exponent P a e)=raw_exponent
 (rename_parameters rho P) (rename_term rho a) (rename_term rho e).
Proof. reflexivity. Qed.
Definition raw_data P a e h n E t u:=And
 (ArithmeticReadbackRawReserve.reserve (Succ Zero) (Add a a) h (count_log P))
 (And (ArithmeticReadbackRawReserve.reserve (rate P) (Succ (raw_exponent P a e)) h (code_log P))
 (And (raw P n E t u) (And (scope P n u)
 (And (counted P (Add a a) u) (ArithmeticPairEnvelope.envelope (raw_exponent P a e) u))))).
Lemma raw_data_rename P a e h n E t u rho : rename_formula rho (raw_data P a e h n E t u)=raw_data
 (rename_parameters rho P) (rename_term rho a) (rename_term rho e) (rename_term rho h)
 (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho u).
Proof. unfold raw_data;cbn [rename_formula];rewrite !ArithmeticReadbackRawReserve.reserve_rename,raw_rename,
 scope_rename,counted_rename,ArithmeticCallEnvelope.envelope_rename,raw_exponent_rename;reflexivity. Qed.
Lemma raw_data_subst P a e h n E t u rho : subst_formula rho (raw_data P a e h n E t u)=raw_data
 (subst_parameters rho P) (subst_term rho a) (subst_term rho e) (subst_term rho h)
 (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho u).
Proof. unfold raw_data;cbn [subst_formula];rewrite !ArithmeticReadbackRawReserve.reserve_subst,raw_subst,
 scope_subst,counted_subst,ArithmeticNaturalTotality.envelope_subst;reflexivity. Qed.
Definition raw_certificate P a e h n E t:=BEx (Exp (code_log P))
 (raw_data (rename_parameters Datatypes.S P) (shift_term a) (shift_term e) (shift_term h)
 (shift_term n) (shift_term E) (shift_term t) (Var 0)).
Lemma raw_certificate_rename P a e h n E t rho : rename_formula rho (raw_certificate P a e h n E t)=raw_certificate
 (rename_parameters rho P) (rename_term rho a) (rename_term rho e) (rename_term rho h)
 (rename_term rho n) (rename_term rho E) (rename_term rho t).
Proof. unfold raw_certificate,BEx;cbn [rename_formula rename_term];rewrite raw_data_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition raw_introduce G P a e h n E t u (HU:derives G (raw_data P a e h n E t u)) :
 derives G (raw_certificate P a e h n E t).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero].
 rewrite raw_data_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[|exact HU].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HU)))))].
 apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ h _ (and_left _ _ _ (and_right _ _ _ HU))).
Defined.
Definition context_count G P n k c
 (HK:derives G (Le (Add n (Mul k (nodes P))) (context_limit P)))
 (HP:derives G (Le (Succ Zero) k)) (BC:derives G (Le c (nodes P))) : derives G (Le (Add n c) (context_limit P)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;eapply transitive;[exact BC|apply ArithmeticDigitBounds.product_lower;exact HP]|exact HK]. Defined.
Definition raw_update_values G P a e n k E t u c h0 h
 (HM:derives G (conditions P))
 (CN:derives G (Le (Add n (Mul h0 (nodes P))) (context_limit P)))
 (CK:derives G (Le (Add k (Mul h0 (nodes P))) (context_limit P)))
 (CR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a h0 (count_log P)))
 (ER:derives G (ArithmeticReadbackRawReserve.reserve (rate P) (Succ e) h0 (code_log P)))
 (HG:derives G (Le (Succ h) h0))
 (HE:derives G (scoped P n k E)) (HL:derives G (listed P a E))
 (HT:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) t c))
 (BC:derives G (Le c (Exp a)))
 (EE:derives G (ArithmeticPairEnvelope.envelope e E)) (ET:derives G (ArithmeticPairEnvelope.envelope e t))
 (HF:derives G (raw P n E t u)) (SU:derives G (scope P n u)) : derives G (raw_data P a e h n E t u).
Proof.
 assert (AS:derives G (Le (Exp a) (nodes P))) by
 (apply ArithmeticExponentLaws.monotone;exact (ArithmeticReadbackRawReserve.current G (Succ Zero) a h0 (count_log P) CR)).
 assert (CS:derives G (Le c (nodes P))) by (eapply transitive;[exact BC|exact AS]).
 assert (PH:derives G (Le (Succ Zero) h0)) by (eapply transitive;[apply successor_monotone,zero|exact HG]).
 pose proof (worker_conditions G P HM) as WM.
 assert (HQ:derives G (ArithmeticReplacementNodesSyntax.capacity (worker_frame P (Exp a)) (nodes P))).
 { eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply ArithmeticDigitBounds.extend_left|apply reflexive]|exact (ArithmeticEnvironmentNodesSetup.node_capacity G _ WM)]. }
 pose proof (ArithmeticReadbackCountReserve.replacement G (worker_frame P (Exp a)) a h0 h (count_log P) t n E u c
 (narrow G P (Exp a) HM (ArithmeticDigitBounds.positive G a) AS) HQ HL HT HF HG CR BC (reflexive G (Exp a))) as NC.
 pose proof (ArithmeticReadbackStepReserve.advance G (rate P) (raw_cost P) (nodes P) (code_log P)
 e (Exp a) h0 h (replacement_rate G P HM) AS HG ER) as EC.
 assert (EB:derives G (Le (raw_exponent P a e) (code_log P))) by
 (apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ h _ EC)).
 assert (LS:derives G (ArithmeticEnvironmentNodesSetup.listed (environment_frame P (nodes P)) E)).
 { eapply list_enlarge;[exact HM|exact AS|apply reflexive| |exact HL].
   apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 2 HE). }
 assert (EU:derives G (ArithmeticPairEnvelope.envelope (raw_exponent P a e) u)).
 { eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.monotone,ArithmeticMultiplicationOrder.right_monotone;exact BC|].
   eapply (ArithmeticReplacementCodeEnvelope.bound G (environment_frame P (nodes P)) (raw_table P) (context_limit P) (context_limit P) (code_log P) t n k E u c e).
   - exact (raw_models G P HM).
   - apply and_intro;[exact HE|apply and_intro;[exact LS|apply and_intro;[exact HT|apply and_intro;[exact HF|]]]].
     apply and_intro;[|apply and_intro;assumption].
     apply and_intro;[exact (context_count G P n h0 c CN PH CS)|].
     apply and_intro;[exact (context_count G P k h0 c CK PH CS)|].
     eapply transitive;[apply ArithmeticReplacementCodeBudget.monotone,ArithmeticMultiplicationOrder.right_monotone;exact BC|exact EB]. }
 apply and_intro;[exact (and_left _ _ _ NC)|].
 apply and_intro;[exact EC|apply and_intro;[exact HF|apply and_intro;[exact SU|apply and_intro;[exact (and_right _ _ _ NC)|exact EU]]]].
Defined.

Definition raw_update_count G P a e n k E t c h0 h
 (HM:derives G (conditions P))
 (CN:derives G (Le (Add n (Mul h0 (nodes P))) (context_limit P)))
 (CK:derives G (Le (Add k (Mul h0 (nodes P))) (context_limit P)))
 (CR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a h0 (count_log P)))
 (ER:derives G (ArithmeticReadbackRawReserve.reserve (rate P) (Succ e) h0 (code_log P)))
 (HG:derives G (Le (Succ h) h0))
 (HE:derives G (scoped P n k E)) (ST:derives G (scope P k t)) (HL:derives G (listed P a E))
 (HT:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) t c))
 (BC:derives G (Le c (Exp a)))
 (EE:derives G (ArithmeticPairEnvelope.envelope e E)) (ET:derives G (ArithmeticPairEnvelope.envelope e t)) :
 derives G (raw_certificate P a e h n E t).
Proof.
 assert (BE:derives G (Le e (code_log P))) by
 (apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) (Succ e) h0 _ ER)).
 assert (BTOT:derives G (ArithmeticUniformRawTransfer.certificate (syntax_bound P) (syntax_table P) (map_bound P) (raw_table P) n E t)).
 { eapply raw_total;[exact HM|exact HE|exact ST| | | |].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact CN].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact CK].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply ArithmeticCallEnvelope.enlarge;[exact BE|exact EE]].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply ArithmeticCallEnvelope.enlarge;[exact BE|exact ET]]. }
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S CN) as PCN;cbn [rename_formula] in PCN.
 pose proof (renaming _ _ Datatypes.S CK) as PCK;cbn [rename_formula] in PCK.
 pose proof (renaming _ _ Datatypes.S CR) as PCR;rewrite ArithmeticReadbackRawReserve.reserve_rename in PCR.
 pose proof (renaming _ _ Datatypes.S ER) as PER;rewrite ArithmeticReadbackRawReserve.reserve_rename in PER.
 pose proof (renaming _ _ Datatypes.S HG) as PHG;cbn [rename_formula] in PHG.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite scoped_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;rewrite listed_rename in PHL.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;rewrite ArithmeticTermNodesProgram.fact_rename in PHT.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula] in PBC.
 pose proof (renaming _ _ Datatypes.S EE) as PEE;rewrite ArithmeticCallEnvelope.envelope_rename in PEE.
 pose proof (renaming _ _ Datatypes.S ET) as PET;rewrite ArithmeticCallEnvelope.envelope_rename in PET.

 eapply ex_elim;[exact BTOT|];unfold shift_formula;rewrite raw_certificate_rename.
 eapply raw_introduce,raw_update_values;
 [relax PHM|relax PCN|relax PCK|relax PCR|relax PER|relax PHG|relax PHE|relax PHL|relax PHT|relax PBC|relax PEE|relax PET| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition raw_update G P a e n k E t h0 h
 (HM:derives G (conditions P))
 (CN:derives G (Le (Add n (Mul h0 (nodes P))) (context_limit P)))
 (CK:derives G (Le (Add k (Mul h0 (nodes P))) (context_limit P)))
 (CR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a h0 (count_log P)))
 (ER:derives G (ArithmeticReadbackRawReserve.reserve (rate P) (Succ e) h0 (code_log P)))
 (HG:derives G (Le (Succ h) h0))
 (HE:derives G (scoped P n k E)) (ST:derives G (scope P k t)) (HL:derives G (listed P a E))
 (HT:derives G (counted P a t))
 (EE:derives G (ArithmeticPairEnvelope.envelope e E)) (ET:derives G (ArithmeticPairEnvelope.envelope e t)) :
 derives G (raw_certificate P a e h n E t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S CN) as PCN;cbn [rename_formula] in PCN.
 pose proof (renaming _ _ Datatypes.S CK) as PCK;cbn [rename_formula] in PCK.
 pose proof (renaming _ _ Datatypes.S CR) as PCR;rewrite ArithmeticReadbackRawReserve.reserve_rename in PCR.
 pose proof (renaming _ _ Datatypes.S ER) as PER;rewrite ArithmeticReadbackRawReserve.reserve_rename in PER.
 pose proof (renaming _ _ Datatypes.S HG) as PHG;cbn [rename_formula] in PHG.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite scoped_rename in PHE.
 pose proof (renaming _ _ Datatypes.S ST) as PST;rewrite scope_rename in PST.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;rewrite listed_rename in PHL.
 pose proof (renaming _ _ Datatypes.S EE) as PEE;rewrite ArithmeticCallEnvelope.envelope_rename in PEE.
 pose proof (renaming _ _ Datatypes.S ET) as PET;rewrite ArithmeticCallEnvelope.envelope_rename in PET.

 eapply ex_elim;[exact HT|];unfold shift_formula;rewrite raw_certificate_rename.
 eapply raw_update_count;
 [relax PHM|relax PCN|relax PCK|relax PCR|relax PER|relax PHG|relax PHE|relax PST|relax PHL|eapply and_right;apply here|eapply and_left;apply here|relax PEE|relax PET].
Defined.
End ArithmeticJointReadbackRaw.
Print Assumptions ArithmeticJointReadbackRaw.raw_total.
Print Assumptions ArithmeticJointReadbackRaw.raw_update.
