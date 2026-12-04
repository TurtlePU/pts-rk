(** Supported environments derive the existing joint environment judgment.
    No new typing judgment replaces the original normalized relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypedOffsetPrefix ArithmeticPrefixTypingSupport ArithmeticPrefixClassifierInterpretation
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentFrame.
Module ArithmeticSupportedEnvironmentInterpretation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticSupportedEnvironmentFrame.ArithmeticSupportedEnvironmentFrame.
Definition class_depth G S r k k' E A (HK:derives G (Eq k k'))
 (HC:derives G (ArithmeticTypedEnvironmentSyntax.classified S r k E A)) :
 derives G (ArithmeticTypedEnvironmentSyntax.classified S r k' E A).
Proof.
 pose proof (eq_subst G k k' (ArithmeticTypedEnvironmentSyntax.classified
  (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S S) (shift_term r) (Var 0) (shift_term E) (shift_term A))) as H.
 unfold inst in H;rewrite !ArithmeticTypedEnvironmentSyntax.classified_subst,
  !ArithmeticHereditaryNormalSetup.parameters_inst,!instantiate_shift_term in H.
 cbn [subst_term replace_zero] in H;exact (H HK HC).
Defined.
Definition value G S P Q N J L r m C n D d k E l F Z i A u V
 (HF:derives G (frame S P Q J L m C n D d k E l F))
 (HU:derives G (Le u L)) (HV:derives G (Le V L))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.value P Q N L r m C n D d l F Z i A u V)) :
 derives G (ArithmeticJointEnvironment.value S N J r k E l F Z i A u V).
Proof.
 pose proof (source_offsets G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF) as MP.
 pose proof (target_offsets G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF) as MQ.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;eapply and_right;exact HE|apply and_intro]].
 - eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [exact (target_normal G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|exact (target_syntax G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    exact (ArithmeticTypingOffsetModels.target_original G Q MQ)|
    exact (ArithmeticHereditaryNormalSetup.original_model G J (target_model G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF))|
    exact (ArithmeticTypingOffsetSetup.target_auxiliary G Q MQ)|
    exact (ArithmeticHereditaryNormalSetup.normal_model G J (target_model G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF))|].
   eapply ArithmeticPrefixTypingSupport.typed;
   [exact MQ|exact (target_amount G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    exact (target_depth G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    exact (target_prefix G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    exact (target_seed G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    eapply and_left;eapply and_right;eapply and_right;exact HE|].
   eapply transitive;[|exact (typing_capacity G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)].
   unfold typing_limit,ArithmeticNormalizedProgram.query,invoke.
   apply pair_monotone;[apply reflexive|];do 2 (apply pair_monotone;[apply reflexive|]).
   apply pair_monotone;[exact HU|apply pair_monotone;[exact HV|apply reflexive]].
 - apply imp_intro;eapply class_depth;
   [apply under,symmetry;exact (source_depth G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|].
   eapply ArithmeticPrefixClassifierInterpretation.classify;
   [relax MP|relax (source_model G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    relax (source_syntax G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    relax (source_normal G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    relax (source_amount G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    relax (source_prefix G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|
    relax (source_seed G _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF)|].
   eapply imp_elim;[apply under;do 3 eapply and_right;exact HE|apply here].
Defined.
Definition witness G S P Q N J L r m C n D d k E l F Z i A
 (HF:derives G (frame S P Q J L m C n D d k E l F))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.witness P Q N L r m C n D d l F Z i A)) :
 derives G (ArithmeticJointEnvironment.witness S N J L r k E l F Z i A).
Proof.
 pose proof (push 2 L G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 unfold ArithmeticJointEnvironment.witness,ArithmeticSupportedEnvironmentSyntax.witness in *.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (value _ (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 N) (ArithmeticHereditaryNormalSetup.up_parameters 2 J));
 [relax PHF| | |apply here].
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 1 ltac:(lia)).
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 0 ltac:(lia)).
Defined.
Definition entries G S P Q N J L r m C n D d k E l F Z
 (HF:derives G (frame S P Q J L m C n D d k E l F))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.entries S P Q N L r m C n D d k E l F Z)) :
 derives G (ArithmeticJointEnvironment.entries S N J L r k E l F Z).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HE) as PHE;unfold raise in PHE;
 rewrite ArithmeticSupportedEnvironmentSyntax.entries_rename in PHE.
 unfold ArithmeticJointEnvironment.entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (witness _ (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 N) (ArithmeticHereditaryNormalSetup.up_parameters 2 J));[relax PHF|].
 eapply ArithmeticSupportedEnvironmentSyntax.use_entries;[relax PHE|apply under,here|apply here].
Defined.
Definition environment G S P Q N J L r m C n D d k E l F Z
 (HF:derives G (frame S P Q J L m C n D d k E l F))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment S P Q N L r m C n D d k E l F Z)) :
 derives G (ArithmeticJointEnvironment.environment S N J L r k E l F Z).
Proof.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;eapply and_right;exact HE|]].
 eapply entries;[exact HF|eapply and_right;eapply and_right;exact HE].
Defined.
End ArithmeticSupportedEnvironmentInterpretation.
Print Assumptions ArithmeticSupportedEnvironmentInterpretation.environment.
