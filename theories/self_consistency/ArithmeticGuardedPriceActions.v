(** Substitution laws for the finite carrier expression used by the paired
    worker. All numerical fields commute with substitution of EA terms. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedWorkerLimitActions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticContextInsertionSyntax ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticElementaryForwardCapacity ArithmeticElementaryForwardModels ArithmeticElementaryForwardSyntax
 ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryReadbackNaturality
 ArithmeticElementaryReplacementSquareSyntax ArithmeticElementarySubstitutionReadbackSyntax
 ArithmeticEnvironmentQuotationModels ArithmeticFormulaActions ArithmeticFusedDataEnvironment
 ArithmeticFusedDomainQuotation ArithmeticFusedIdentityLimit ArithmeticFusedRankOneBeta
 ArithmeticFusedTerminalEnvironment ArithmeticFusedWorkerStep ArithmeticFusedZeroApplicationClosure
 ArithmeticFusedZeroApplicationRoom ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroBinderRoom
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroInitialFrame
 ArithmeticFusedZeroObserved ArithmeticFusedZeroReentry ArithmeticFusedZeroSelection ArithmeticFusedZeroVariable
 ArithmeticGroundHornSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram ArithmeticHornProofs
 ArithmeticInductionSyntax ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentSetup
 ArithmeticJointApplicationBounds ArithmeticJointReadbackExport ArithmeticJointReadbackInitialSetup
 ArithmeticJointReadbackOutputPackage ArithmeticJointReadbackReplacementInput ArithmeticJointReadbackSetup
 ArithmeticAffineIterationEnvelope ArithmeticJointWorkerHelpers ArithmeticJointWorkerIteration ArithmeticJointWorkerReserve
 ArithmeticLogicalDeductions ArithmeticNormalCallBounds ArithmeticNormalizedProgram ArithmeticNumericEnvelopes
 ArithmeticOrderDeductions ArithmeticPolynomialTermEnvelope ArithmeticPolynomialWorkerScope
 ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticQuoteEnvelopes ArithmeticRawInterchangeModelSyntax
 ArithmeticRawNormalRecoverySyntax ArithmeticRawReplacementTotalSetup ArithmeticReadbackRecoverySyntax
 ArithmeticReadbackShapeSyntax ArithmeticRelativeHornActions ArithmeticScopeCarrier
 ArithmeticSerializationBounds ArithmeticStrongInduction ArithmeticSuccessorDeductions
 ArithmeticSupportedLiftActions ArithmeticSupportedLiftInstances ArithmeticSupportedLiftNumerics
 ArithmeticTermTowerBounds ArithmeticTypedModelSyntax ArithmeticTypingOffsetLimitActions
 ArithmeticUniformRawInterchange ArithmeticUniformRawReplacement ArithmeticUniformRawWeakSyntax
 ArithmeticUniversalBlocks ElementaryArithmetic ElementaryArithmeticSyntax StructuralCodes.
Module ArithmeticGuardedPriceActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ListNotations.
Section SupportedLiftActions.
Import ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics
 ArithmeticSupportedLiftInstances.ArithmeticSupportedLiftInstances
 ArithmeticSupportedLiftActions.ArithmeticSupportedLiftActions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticFormulaActions.ArithmeticFormulaActions.
Lemma supported_lift_actions_rate_subst f : subst_term f ArithmeticJointWorkerIteration.rate=ArithmeticJointWorkerIteration.rate.
Proof. unfold ArithmeticJointWorkerIteration.rate,ArithmeticPolynomialTermEnvelope.affine_rate;apply ArithmeticCallSyntax.numeral_subst. Qed.
Lemma supported_lift_actions_data_limit_subst b h f : subst_term f (ArithmeticJointWorkerReserve.data_limit b h)=
 ArithmeticJointWorkerReserve.data_limit (subst_term f b) (subst_term f h).
Proof. unfold ArithmeticJointWorkerReserve.data_limit;cbn [subst_term];
 unfold ArithmeticJointWorkerIteration.budget;
 rewrite ArithmeticAffineIterationEnvelope.value_subst,supported_lift_actions_rate_subst;reflexivity. Qed.
Lemma supported_lift_actions_increment_subst b h f : subst_term f (ArithmeticJointWorkerReserve.increment b h)=
 ArithmeticJointWorkerReserve.increment (subst_term f b) (subst_term f h).
Proof. unfold ArithmeticJointWorkerReserve.increment;rewrite ArithmeticTermTowerBounds.iterate_subst,supported_lift_actions_data_limit_subst;reflexivity. Qed.
Lemma supported_lift_actions_helper_limit_subst B b h i f : subst_term f (ArithmeticJointWorkerReserve.helper_limit B b h i)=
 ArithmeticJointWorkerReserve.helper_limit (subst_term f B) (subst_term f b) (subst_term f h) (subst_term f i).
Proof. unfold ArithmeticJointWorkerReserve.helper_limit,ArithmeticJointWorkerHelpers.reserve;
 cbn [subst_term];rewrite supported_lift_actions_increment_subst;reflexivity. Qed.
Lemma supported_lift_actions_lookup_limit_subst D f : subst_term f (lookup_limit D)=lookup_limit (subst_term f D).
Proof. unfold lookup_limit;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite ArithmeticBoundedWorkerLimitActions.binary_subst;reflexivity. Qed.
Lemma supported_lift_actions_floor_subst D h f : subst_term f (floor D h)=floor (subst_term f D) (subst_term f h).
Proof. unfold floor;cbn [subst_term];rewrite supported_lift_actions_lookup_limit_subst,ArithmeticCallSyntax.invoke_subst,
 ArithmeticSerializationBounds.limit_subst,ArithmeticPolynomialWorkerScope.capacity_subst;reflexivity. Qed.
End SupportedLiftActions.

Section FusedZeroVariable.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedZeroVariable.ArithmeticFusedZeroVariable.
Lemma fused_zero_variable_large_subst H f:subst_term f (ArithmeticFusedZeroBinderRoom.large H)=ArithmeticFusedZeroBinderRoom.large (subst_term f H).
Proof. unfold ArithmeticFusedZeroBinderRoom.large;cbn [subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma fused_zero_variable_worker_subst H f:subst_term f (ArithmeticFusedZeroBinderRoom.worker H)=ArithmeticFusedZeroBinderRoom.worker (subst_term f H).
Proof. unfold ArithmeticFusedZeroBinderRoom.worker,ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;
 cbn [map subst_term];rewrite fused_zero_variable_large_subst;reflexivity. Qed.
End FusedZeroVariable.

Section ElementaryForwardCapacity.
Import ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticElementaryForwardSyntax.ArithmeticElementaryForwardSyntax
 ArithmeticElementaryForwardModels.ArithmeticElementaryForwardModels
 ArithmeticElementaryForwardCapacity.ArithmeticElementaryForwardCapacity.
Lemma elementary_forward_capacity_limit_subst A rho : subst_term rho (limit A)=limit (subst_term rho A).
Proof. unfold limit;apply ArithmeticTermTowerBounds.iterate_subst. Qed.
End ElementaryForwardCapacity.

Section UniformRawInterchange.
Import ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax
 ArithmeticUniformRawWeakSyntax.ArithmeticUniformRawWeakSyntax
 ArithmeticUniformRawInterchange.ArithmeticUniformRawInterchange StructuralCodes.
Lemma uniform_raw_interchange_base_subst f rho : subst_term rho (base f)=base (fun i=>subst_term rho (f i)).
Proof. unfold base;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma uniform_raw_interchange_basis_subst f P F g rho : ArithmeticIteratedEnvironmentSetup.subst_parameters rho (basis f P F g)=
 basis (fun i=>subst_term rho (f i)) (subst_term rho P) (subst_term rho F) (fun i=>subst_term rho (g i)).
Proof. unfold basis;rewrite ArithmeticIteratedEnvironmentBounds.instance_subst,uniform_raw_interchange_base_subst;reflexivity. Qed.
Lemma uniform_raw_interchange_whole_subst f P F g h rho : ArithmeticRawReplacementTotalSetup.subst_parameters rho (whole f P F g h)=
 whole (fun i=>subst_term rho (f i)) (subst_term rho P) (subst_term rho F) (fun i=>subst_term rho (g i)) (fun i=>subst_term rho (h i)).
Proof.
 unfold whole.
 change (ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (ArithmeticIteratedEnvironmentSetup.subst_parameters rho (basis f P F g))
 (subst_term rho (h 0)) (subst_term rho (h 1)) (subst_term rho (h 2)) =
 ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (basis (fun i=>subst_term rho (f i)) (subst_term rho P) (subst_term rho F) (fun i=>subst_term rho (g i)))
 (subst_term rho (h 0)) (subst_term rho (h 1)) (subst_term rho (h 2))).
 rewrite uniform_raw_interchange_basis_subst;reflexivity. Qed.
Lemma uniform_raw_interchange_limit_subst f rho : subst_term rho (limit f)=limit (fun i=>subst_term rho (f i)).
Proof. unfold limit;rewrite ArithmeticRawInterchangeModelSyntax.completion_size_subst,uniform_raw_interchange_whole_subst;reflexivity. Qed.
End UniformRawInterchange.

Section JointReadbackExport.
Import ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticJointReadbackExport.ArithmeticJointReadbackExport
 ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Lemma joint_readback_export_template_subst B V M Q rho : ArithmeticJointReadbackSetup.subst_parameters rho (template B V M Q)=
 template (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q).
Proof. unfold template;rewrite ArithmeticJointReadbackInitialSetup.parameters_subst;reflexivity. Qed.
Lemma joint_readback_export_normal_subst B V M Q rho : subst_term rho (normal B V M Q)=normal (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.normal_bound (joint_readback_export_template_subst B V M Q rho)). Qed.
Lemma joint_readback_export_storage_subst B V M Q A rho : subst_term rho (storage B V M Q A)=storage (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho A).
Proof. unfold storage;cbn [subst_term];rewrite ArithmeticJointReadbackOutputPackage.storage_subst,joint_readback_export_normal_subst;reflexivity. Qed.
Lemma joint_readback_export_original_subst B V M Q rho : subst_term rho (original B V M Q)=original (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.syntax_bound (joint_readback_export_template_subst B V M Q rho)). Qed.
Lemma joint_readback_export_raw_subst B V M Q rho : subst_term rho (raw B V M Q)=raw (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.map_bound (joint_readback_export_template_subst B V M Q rho)). Qed.
End JointReadbackExport.

Section FusedDomainQuotation.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedDomainQuotation.ArithmeticFusedDomainQuotation.
Lemma fused_domain_quotation_small_subst D f : subst_term f (small D)=small (subst_term f D).
Proof. unfold small;rewrite ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma fused_domain_quotation_capacity_subst D f : subst_term f (capacity D)=capacity (subst_term f D).
Proof. unfold capacity;rewrite ArithmeticQuoteEnvelopes.limit_subst,fused_domain_quotation_small_subst;reflexivity. Qed.
End FusedDomainQuotation.

Section FusedZeroFrameProvider.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Lemma fused_zero_frame_provider_seed_sub B b h f:subst_term f (ArithmeticFusedTerminalEnvironment.seed B b h)=ArithmeticFusedTerminalEnvironment.seed (subst_term f B) (subst_term f b) (subst_term f h).
Proof. unfold ArithmeticFusedTerminalEnvironment.seed;cbn [subst_term];rewrite supported_lift_actions_helper_limit_subst,supported_lift_actions_data_limit_subst;reflexivity. Qed.
End FusedZeroFrameProvider.

Section FusedZeroFrameLeaves.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Lemma fused_zero_frame_leaves_app_worker_subst H f:subst_term f (ArithmeticFusedZeroApplicationRoom.worker H)=ArithmeticFusedZeroApplicationRoom.worker (subst_term f H).
Proof. unfold ArithmeticFusedZeroApplicationRoom.worker,ArithmeticFusedZeroApplicationRoom.replacement,ArithmeticHereditaryProgram.query;cbn [subst_term];
 rewrite ArithmeticCallSyntax.invoke_subst,ArithmeticJointApplicationBounds.limit_subst;cbn [map];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma fused_zero_frame_leaves_binder_normal_subst H C f:subst_term f (ArithmeticFusedZeroBinderRoom.normal H C)=
 ArithmeticFusedZeroBinderRoom.normal (subst_term f H) (subst_term f C).
Proof. unfold ArithmeticFusedZeroBinderRoom.normal,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;
 cbn [map];rewrite fused_zero_variable_large_subst;reflexivity. Qed.
Lemma fused_zero_frame_leaves_app_normal_subst H f:subst_term f (ArithmeticFusedZeroApplicationRoom.normal H)=ArithmeticFusedZeroApplicationRoom.normal (subst_term f H).
Proof. unfold ArithmeticFusedZeroApplicationRoom.normal,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];
 rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
End FusedZeroFrameLeaves.

Section ElementaryReplacementSquareSyntax.
Import ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticElementaryReplacementSquareSyntax.ArithmeticElementaryReplacementSquareSyntax
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Lemma elementary_replacement_square_syntax_completion_subst f rho : subst_term rho (completion f)=completion (fun i=>subst_term rho (f i)).
Proof. unfold completion;rewrite uniform_raw_interchange_limit_subst;reflexivity. Qed.
Lemma elementary_replacement_square_syntax_square_subst f V g rho i : subst_term rho (square f V g i)=
 square (fun z=>subst_term rho (f z)) (subst_term rho V) (fun z=>subst_term rho (g z)) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]]]]]]]]]]]];cbn [square];rewrite ?elementary_replacement_square_syntax_completion_subst;reflexivity. Qed.
Lemma elementary_replacement_square_syntax_target_subst f rho : subst_term rho (target f)=target (fun i=>subst_term rho (f i)).
Proof. unfold target;rewrite ArithmeticElementarySubstitutionReadbackSyntax.target_subst.
 apply ArithmeticElementarySubstitutionReadbackSyntax.target_ext;intro i;apply elementary_replacement_square_syntax_square_subst. Qed.
End ElementaryReplacementSquareSyntax.

Section ElementaryReadbackNaturality.
Import ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticElementaryReadbackNaturality.ArithmeticElementaryReadbackNaturality
 ArithmeticFormulaActions.ArithmeticFormulaActions.
Lemma elementary_readback_naturality_bound_subst V Y rho : subst_term rho (bound V Y)=bound (subst_term rho V) (subst_term rho Y).
Proof. apply ArithmeticJointReadbackReplacementInput.output_bound_subst. Qed.
Lemma elementary_readback_naturality_storage_subst B V M Y D rho : subst_term rho (storage B V M Y D)=
 storage (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Y) (subst_term rho D).
Proof. unfold storage,initial,seed;rewrite joint_readback_export_storage_subst,
 ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst,elementary_readback_naturality_bound_subst;reflexivity. Qed.
Lemma elementary_readback_naturality_original_subst B V M Y D rho : subst_term rho (original B V M Y D)=
 original (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Y) (subst_term rho D).
Proof. unfold original,initial,seed;rewrite joint_readback_export_original_subst,
 ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst;reflexivity. Qed.
Lemma elementary_readback_naturality_normal_subst B V M Y D rho : subst_term rho (normal B V M Y D)=
 normal (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Y) (subst_term rho D).
Proof. unfold normal,initial,seed;rewrite joint_readback_export_normal_subst,
 ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst;reflexivity. Qed.
Lemma elementary_readback_naturality_raw_subst B V M Y D rho : subst_term rho (raw B V M Y D)=
 raw (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Y) (subst_term rho D).
Proof. unfold raw,initial,seed;rewrite joint_readback_export_raw_subst,
 ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst;reflexivity. Qed.
Lemma elementary_readback_naturality_instance_subst f rho i : subst_term rho (instance f i)=instance (fun j=>subst_term rho (f j)) i.
Proof. unfold instance;do 33 (destruct i as [|i];[cbn beta iota;rewrite ?elementary_readback_naturality_storage_subst,?elementary_readback_naturality_original_subst,?elementary_readback_naturality_normal_subst,?elementary_readback_naturality_raw_subst,?elementary_readback_naturality_bound_subst;reflexivity|]);reflexivity. Qed.
Lemma elementary_readback_naturality_target_subst f rho : subst_term rho (target f)=target (fun i=>subst_term rho (f i)).
Proof. unfold target;rewrite elementary_replacement_square_syntax_target_subst;
 apply ArithmeticElementaryReplacementSquareSyntax.target_ext;intro i;apply elementary_readback_naturality_instance_subst. Qed.
End ElementaryReadbackNaturality.

Section ElementaryNormalTypeNaturality.
Import ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticElementaryNormalTypeNaturality.ArithmeticElementaryNormalTypeNaturality
 ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Lemma elementary_normal_type_naturality_read_size_subst Q rho : subst_term rho (read_size Q)=read_size (subst_parameters rho Q).
Proof. unfold read_size;rewrite ArithmeticEnvironmentQuotationModels.read_size_subst;reflexivity. Qed.
Lemma elementary_normal_type_naturality_env_size_subst Q rho : subst_term rho (env_size Q)=env_size (subst_parameters rho Q).
Proof. unfold env_size;rewrite ArithmeticEnvironmentQuotationModels.env_size_subst;reflexivity. Qed.
Lemma elementary_normal_type_naturality_instance_subst Q f U I ct cu rho i : subst_term rho (instance Q f U I ct cu i)=
 instance (subst_parameters rho Q) (fun j=>subst_term rho (f j)) (subst_term rho U) (subst_term rho I) (subst_term rho ct) (subst_term rho cu) i.
Proof. unfold instance;do 33 (destruct i as [|i];[cbn beta iota;rewrite ?elementary_normal_type_naturality_read_size_subst,?elementary_normal_type_naturality_env_size_subst;reflexivity|]);reflexivity. Qed.
Lemma elementary_normal_type_naturality_target_subst Q f rho : subst_term rho (target Q f)=target (subst_parameters rho Q) (fun i=>subst_term rho (f i)).
Proof. unfold target;rewrite elementary_readback_naturality_target_subst;
 apply ArithmeticElementaryReadbackNaturality.target_ext;intro i;apply elementary_normal_type_naturality_instance_subst. Qed.
Lemma elementary_normal_type_naturality_count_subst Q rho : subst_term rho (count Q)=count (subst_parameters rho Q).
Proof. unfold count;rewrite elementary_readback_naturality_normal_subst,elementary_normal_type_naturality_read_size_subst,elementary_normal_type_naturality_env_size_subst;reflexivity. Qed.
Lemma elementary_normal_type_naturality_capacity_subst Q f rho : subst_term rho (capacity Q f)=capacity (subst_parameters rho Q) (fun i=>subst_term rho (f i)).
Proof.
 change (subst_term rho (ArithmeticElementaryForwardCapacity.limit (Add (target Q f) (count Q)))=
 ArithmeticElementaryForwardCapacity.limit (Add (target (subst_parameters rho Q) (fun i=>subst_term rho (f i))) (count (subst_parameters rho Q)))).
 rewrite elementary_forward_capacity_limit_subst;cbn [subst_term];rewrite elementary_normal_type_naturality_target_subst,elementary_normal_type_naturality_count_subst;reflexivity.
Qed.
End ElementaryNormalTypeNaturality.

Section FusedZeroApplicationClosure.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroApplicationClosure.ArithmeticFusedZeroApplicationClosure.
Lemma fused_zero_application_closure_capacity_subst N f:subst_term f (capacity N)=capacity (subst_parameters f N).
Proof. unfold capacity;rewrite elementary_normal_type_naturality_capacity_subst;reflexivity. Qed.
End FusedZeroApplicationClosure.




Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Lemma data_action x y f:subst_term f (ArithmeticFusedZeroBinderBudget.data x y)=ArithmeticFusedZeroBinderBudget.data (subst_term f x) (subst_term f y).
Proof. reflexivity. Qed.
Lemma seed_action x y f:subst_term f (ArithmeticFusedZeroBinderBudget.seed x y)=ArithmeticFusedZeroBinderBudget.seed (subst_term f x) (subst_term f y).
Proof. unfold ArithmeticFusedZeroBinderBudget.seed,ArithmeticFusedZeroReentry.scope_limit,ArithmeticFusedZeroReentry.size.
 cbn [subst_term];rewrite ArithmeticJointApplicationBounds.limit_subst,ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticCallSyntax.invoke_subst;
 cbn [map];rewrite !ArithmeticUniformRawReplacement.size_subst,data_action;reflexivity. Qed.
Lemma old_sub O f:subst_term f (old O)=old (subst_parameters f O).
Proof. unfold old;cbn [sum fold_right subst_term];rewrite ArithmeticRawNormalRecoverySyntax.limit_subst,!ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma entry_sub O k n E f:subst_term f (entry O k n E)=entry (subst_parameters f O) (subst_term f k) (subst_term f n) (subst_term f E).
Proof. unfold entry;cbn [sum fold_right subst_term];rewrite old_sub;reflexivity. Qed.
Lemma work_sub O K k n E L f:subst_term f (work O K k n E L)=work (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f n) (subst_term f E) (subst_term f L).
Proof. unfold work;cbn [sum fold_right subst_term];rewrite seed_action,entry_sub;reflexivity. Qed.
Lemma log_sub O K k C n D E L f:subst_term f (log O K k C n D E L)=log (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold log;cbn [sum fold_right subst_term];unfold ArithmeticFusedZeroInitialFrame.log_start,ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent;cbn [subst_term];rewrite work_sub;reflexivity. Qed.
Lemma base_sub O K k n E L f:subst_term f (base O K k n E L)=base (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f n) (subst_term f E) (subst_term f L).
Proof. unfold base;cbn [sum fold_right subst_term];rewrite old_sub,ArithmeticTypedModelSyntax.model_limit_subst,work_sub;reflexivity. Qed.
Lemma data_sub O K k C n D E L f:subst_term f (data O K k C n D E L)=data (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold data;cbn [sum fold_right subst_term];rewrite supported_lift_actions_data_limit_subst,log_sub;reflexivity. Qed.
Lemma helpers_sub O K k C n D E L f:subst_term f (helpers O K k C n D E L)=helpers (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold helpers;cbn [sum fold_right subst_term];rewrite supported_lift_actions_helper_limit_subst,base_sub,log_sub;reflexivity. Qed.
Lemma width_sub O k n E f:subst_term f (width O k n E)=width (subst_parameters f O) (subst_term f k) (subst_term f n) (subst_term f E).
Proof. unfold width;cbn [sum fold_right subst_term];rewrite ArithmeticUniformRawReplacement.size_subst,data_action,entry_sub;reflexivity. Qed.
Lemma terminal_size_sub O K k C n D E L f:subst_term f (terminal_size O K k C n D E L)=terminal_size (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold terminal_size;cbn [sum fold_right subst_term];rewrite fused_zero_frame_provider_seed_sub,ArithmeticScopeCarrier.scope_limit_subst,ArithmeticNormalCallBounds.both_subst,fused_zero_variable_worker_subst,fused_zero_frame_leaves_app_worker_subst,base_sub,log_sub,width_sub;reflexivity. Qed.
Lemma source_syntax_size_sub O K k C n D E L f:subst_term f (source_syntax_size O K k C n D E L)=source_syntax_size (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold source_syntax_size;cbn [sum fold_right subst_term];rewrite ArithmeticTypingOffsetLimitActions.output_subst,supported_lift_actions_floor_subst,old_sub,helpers_sub,data_sub;reflexivity. Qed.
Lemma source_normal_size_sub O K k C n D E L f:subst_term f (source_normal_size O K k C n D E L)=source_normal_size (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold source_normal_size;cbn [sum fold_right subst_term];rewrite ArithmeticTypingOffsetLimitActions.output_aux_subst,supported_lift_actions_floor_subst,old_sub,helpers_sub,data_sub;reflexivity. Qed.
Lemma syntax_sub P f:subst_term f (syntax_bound P)=syntax_bound (subst_parameters f P). Proof. reflexivity. Qed.
Lemma normal_sub P f:subst_term f (normal_bound P)=normal_bound (subst_parameters f P). Proof. reflexivity. Qed.
Lemma target_size_sub O K k C n D E L f:subst_term f (target_size O K k C n D E L)=target_size (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold target_size;cbn [sum fold_right subst_term];rewrite source_syntax_size_sub,source_normal_size_sub,fused_zero_frame_leaves_binder_normal_subst,fused_zero_frame_leaves_app_normal_subst,fused_zero_application_closure_capacity_subst,ArithmeticPolynomialWorkerScope.capacity_subst,fused_domain_quotation_capacity_subst;cbn [subst_term];rewrite !width_sub,!data_sub;rewrite !(syntax_sub (terminal_instance _ _ _ _ _ _ _ _)),!(normal_sub (terminal_instance _ _ _ _ _ _ _ _));unfold terminal_instance;rewrite !ArithmeticTypedModelSyntax.instance_subst,terminal_size_sub;reflexivity. Qed.

Import ArithmeticFusedZeroObserved.ArithmeticFusedZeroObserved.
Lemma ceiling_sub O K k C n D E L f:subst_term f (ceiling O K k C n D E L)=
 ceiling (subst_parameters f O) (subst_parameters f K) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f L).
Proof. unfold ceiling;cbn [sum fold_right subst_term];
 rewrite ArithmeticTypedModelSyntax.syntax_limit_subst,ArithmeticTypingOffsetLimitActions.output_subst,ArithmeticTypingOffsetLimitActions.output_aux_subst,
 supported_lift_actions_floor_subst,source_syntax_size_sub,source_normal_size_sub,terminal_size_sub,target_size_sub,helpers_sub,data_sub;reflexivity. Qed.

Import ArithmeticFusedRankOneBeta.ArithmeticFusedRankOneBeta.
Lemma env_sub n U f:subst_term f (maximum_env n U)=maximum_env (subst_term f n) (subst_term f U).
Proof. unfold maximum_env;rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticFusedIdentityLimit.bound_subst;reflexivity. Qed.
Lemma inputs_sub n t C U f:subst_term f (inputs n t C U)=inputs (subst_term f n) (subst_term f t) (subst_term f C) (subst_term f U).
Proof. unfold inputs;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term];rewrite env_sub;reflexivity. Qed.
Lemma output_sub n t C U f:subst_term f (output n t C U)=output (subst_term f n) (subst_term f t) (subst_term f C) (subst_term f U).
Proof. unfold output;rewrite ArithmeticUniformRawReplacement.size_subst,inputs_sub;reflexivity. Qed.
Lemma rank_work_sub O K n D t A C U f:subst_term f (worker O K n D t A C U)=worker (subst_parameters f O) (subst_parameters f K)
 (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f C) (subst_term f U).
Proof. unfold worker;rewrite ceiling_sub,ArithmeticContextInsertionSyntax.binary_subst,env_sub,ArithmeticFusedDataEnvironment.limit_subst;reflexivity. Qed.
Lemma expense_sub O K n D Ann t A C U f:subst_term f (expense O K n D Ann t A C U)=expense (subst_parameters f O) (subst_parameters f K)
 (subst_term f n) (subst_term f D) (subst_term f Ann) (subst_term f t) (subst_term f A) (subst_term f C) (subst_term f U).
Proof. unfold expense;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term];rewrite rank_work_sub.
 unfold ArithmeticFusedWorkerStep.sub,ArithmeticFusedWorkerStep.app,ArithmeticHereditaryProgram.query;rewrite !ArithmeticCallSyntax.invoke_subst;
 cbn [map subst_term];rewrite output_sub,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
End ArithmeticGuardedPriceActions.
