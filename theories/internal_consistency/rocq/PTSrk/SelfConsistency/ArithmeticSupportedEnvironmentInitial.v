(** Initialize supported environments from the existing literal joint
    environment, retaining its actual worker witnesses and field envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticPrefixTypingSupport ArithmeticPrefixClassifierInitial ArithmeticSupportedEnvironmentSyntax ArithmeticTypingSupportSelection.
Module ArithmeticSupportedEnvironmentInitial.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition frame S T P Q:=And (ArithmeticHereditaryNormalSetup.conditions S) (And (ArithmeticHereditaryNormalSetup.conditions T) (And (ArithmeticTypingOffsetSetup.conditions P) (And (ArithmeticTypingOffsetSetup.conditions Q) (And (Le (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticTypingOffsetParameters.src_bound P)) (And (Le (ArithmeticHereditaryNormalSetup.normal_bound S) (ArithmeticTypingOffsetParameters.src_bound P)) (And (Le (ArithmeticHereditaryNormalSetup.syntax_bound T) (ArithmeticTypingOffsetParameters.src_bound Q)) (Le (ArithmeticHereditaryNormalSetup.normal_bound T) (ArithmeticTypingOffsetParameters.src_bound Q)))))))).
Lemma frame_rename S T P Q f : rename_formula f (frame S T P Q)=frame
 (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticHereditaryNormalSetup.rename_parameters f T)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q).
Proof. unfold frame;cbn [rename_formula];rewrite !ArithmeticHereditaryNormalSetup.conditions_rename,
 !ArithmeticTypingOffsetSetup.conditions_rename;reflexivity. Qed.
Definition source_model G S T P Q (H:derives G (frame S T P Q)) : derives G (ArithmeticHereditaryNormalSetup.conditions S).
Proof. exact (and_left _ _ _ H). Defined.
Definition target_model G S T P Q (H:derives G (frame S T P Q)) : derives G (ArithmeticHereditaryNormalSetup.conditions T).
Proof. eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_offsets G S T P Q (H:derives G (frame S T P Q)) : derives G (ArithmeticTypingOffsetSetup.conditions P).
Proof. eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_offsets G S T P Q (H:derives G (frame S T P Q)) : derives G (ArithmeticTypingOffsetSetup.conditions Q).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_syntax G S T P Q (H:derives G (frame S T P Q)) : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticTypingOffsetParameters.src_bound P)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_normal G S T P Q (H:derives G (frame S T P Q)) : derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound S) (ArithmeticTypingOffsetParameters.src_bound P)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_syntax G S T P Q (H:derives G (frame S T P Q)) : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound T) (ArithmeticTypingOffsetParameters.src_bound Q)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_normal G S T P Q (H:derives G (frame S T P Q)) : derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound T) (ArithmeticTypingOffsetParameters.src_bound Q)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact H. Defined.
Section Mode.
Variable retained:bool.
Definition value_for G S T P Q N L r m C n D Z i A u V
 (HF:derives G (frame S T P Q))
 (HE:derives G (ArithmeticJointEnvironment.value S N T r m C n D Z i A u V)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.value_for retained) P Q N L r m C n D Zero n D Z i A u V).
Proof.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;eapply and_right;exact HE|apply and_intro]].
 - eapply (ArithmeticTypingSupportSelection.initial retained);[exact (target_offsets G S T P Q HF)|].
   eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [exact (target_normal G S T P Q HF)|exact (target_syntax G S T P Q HF)|
    exact (ArithmeticHereditaryNormalSetup.original_model G T (target_model G S T P Q HF))|
    exact (ArithmeticTypingOffsetSetup.source_original G Q (target_offsets G S T P Q HF))|
    exact (ArithmeticHereditaryNormalSetup.normal_model G T (target_model G S T P Q HF))|
    exact (ArithmeticTypingOffsetSetup.source_auxiliary G Q (target_offsets G S T P Q HF))|
    eapply and_left;eapply and_right;eapply and_right;exact HE].
 - apply imp_intro;eapply ArithmeticPrefixClassifierInitial.initialize;
   [relax (source_model G S T P Q HF)|relax (source_offsets G S T P Q HF)|
    relax (source_syntax G S T P Q HF)|relax (source_normal G S T P Q HF)|].
   eapply imp_elim;[apply under;do 3 eapply and_right;exact HE|apply here].
Defined.
Definition witness_for G S T P Q N L r m C n D Z i A
 (HF:derives G (frame S T P Q))
 (HE:derives G (ArithmeticJointEnvironment.witness S N T L r m C n D Z i A)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q N L r m C n D Zero n D Z i A).
Proof.
 pose proof (push 2 L G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 unfold ArithmeticJointEnvironment.witness,ArithmeticSupportedEnvironmentSyntax.witness_for in *.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (value_for _ (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 T) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
  (ArithmeticTypingOffsetParameters.up_parameters 2 Q) (ArithmeticHereditaryNormalSetup.up_parameters 2 N));
 [relax PHF|apply here].
Defined.
Definition entries_for G S T P Q N L r m C n D Z
 (HF:derives G (frame S T P Q))
 (HE:derives G (ArithmeticJointEnvironment.entries S N T L r m C n D Z)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.entries_for retained) S P Q N L r m C n D Zero m C n D Z).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HE) as PHE;unfold raise in PHE;
 rewrite ArithmeticJointEnvironment.entries_rename in PHE.
 unfold ArithmeticSupportedEnvironmentSyntax.entries_for;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (witness_for _ (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 T) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
  (ArithmeticTypingOffsetParameters.up_parameters 2 Q) (ArithmeticHereditaryNormalSetup.up_parameters 2 N));[relax PHF|].
 eapply ArithmeticJointEnvironment.use_entries;[relax PHE|apply under,here|apply here].
Defined.
Definition initialize_for G S T P Q N L r m C n D Z
 (HF:derives G (frame S T P Q))
 (HE:derives G (ArithmeticJointEnvironment.environment S N T L r m C n D Z)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N L r m C n D Zero m C n D Z).
Proof.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;eapply and_right;exact HE|]].
 eapply entries_for;[exact HF|eapply and_right;eapply and_right;exact HE].
Defined.
End Mode.
Definition value := value_for false.
Definition witness := witness_for false.
Definition entries := entries_for false.
Definition initialize := initialize_for false.
End ArithmeticSupportedEnvironmentInitial.
Print Assumptions ArithmeticSupportedEnvironmentInitial.initialize.
