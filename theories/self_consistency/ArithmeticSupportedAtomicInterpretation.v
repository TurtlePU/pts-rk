(** Supported environments whose actual images cannot be lambdas need only
    the destination typing interpretation. No larger source observer or
    source-prefix classifier interpretation is required. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticFixedOriginInterpretation
 ArithmeticPrefixTypingSupport ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentFrame ArithmeticFusedFutureTyping ArithmeticFusedSpineImages.
Module ArithmeticSupportedAtomicInterpretation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation tr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation tu:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation cap:=ArithmeticTypingOffsetParameters.out_aux_bound.
Local Abbreviation typing_limit:=ArithmeticSupportedEnvironmentFrame.typing_limit.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition frame Q J L n D d l F:=And (ArithmeticFusedFutureTyping.interpretation Q J)
 (And (Le d (ArithmeticTypingOffsetParameters.amount Q)) (And (Eq l (Add n d))
 (And (ArithmeticTypedOffsetPrefix.state Q n D d F) (And (Le F (ArithmeticFixedOriginInterpretation.seed Q))
 (Le (typing_limit l F L) (cap Q)))))).
Lemma frame_ren Q J L n D d l F f:rename_formula f (frame Q J L n D d l F)=
 frame (tr f Q) (rename_parameters f J) (rename_term f L) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f l) (rename_term f F).
Proof. unfold frame;cbn [rename_formula];rewrite ArithmeticFusedFutureTyping.interpretation_ren,ArithmeticTypedOffsetPrefix.state_rename,
 ArithmeticFixedOriginInterpretation.seed_rename,ArithmeticSupportedEnvironmentFrame.typing_limit_rename;reflexivity. Qed.
Definition typed G Q J L n D d l F u V (H:derives G (frame Q J L n D d l F))
 (BU:derives G (Le u L)) (BV:derives G (Le V L))
 (SP:derives G (ArithmeticPrefixTypingSupport.support Q L n D d l F u V)):
 derives G (typing J l F u V).
Proof.
 pose proof (and_left _ _ _ H) as MI.
 assert (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q)) by (getH MI).
 assert (MJ:derives G (conditions J)) by (getH MI).
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (cap Q) (normal_bound J)
 (ArithmeticTypingOffsetParameters.out_bound Q) (syntax_bound J) (ArithmeticTypingOffsetParameters.out_original Q)
 (syntax_table J) (ArithmeticTypingOffsetParameters.out_aux Q) (normal_table J) ArithmeticNormalizedProgram.Typing [l;F;u;V]);
 [getH MI|getH MI|exact (ArithmeticTypingOffsetModels.target_original _ _ MQ)|exact (original_model _ _ MJ)|
 exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ MQ)|exact (normal_model _ _ MJ)|].
 eapply ArithmeticPrefixTypingSupport.typed;[exact MQ|getH H|getH H|getH H|getH H|exact SP|].
 eapply transitive;[|getH H].
 unfold typing_limit,ArithmeticSupportedEnvironmentFrame.typing_limit,ArithmeticNormalizedProgram.query,invoke.
 apply pair_monotone;[apply reflexive|];do 2 (apply pair_monotone;[apply reflexive|]).
 apply pair_monotone;[exact BU|apply pair_monotone;[exact BV|apply reflexive]].
Defined.
Definition value G O P Q N J L r m C n D d k E l F Z i A u V
 (HF:derives G (frame Q J L n D d l F)) (HH:derives G (ArithmeticFusedSpineImages.images N k Z))
 (BI:derives G (Le (Succ i) k)) (BU:derives G (Le u L)) (BV:derives G (Le V L))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.value P Q N L r m C n D d l F Z i A u V)):
 derives G (ArithmeticJointEnvironment.value O N J r k E l F Z i A u V).
Proof.
 apply and_intro;[getH HE|apply and_intro;[getH HE|apply and_intro]].
 - eapply typed;[exact HF|exact BU|exact BV|getH HE].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;eapply ArithmeticFusedSpineImages.use;[exact HH|exact BI|getH HE]|apply here].
Defined.
Definition witness G O P Q N J L r m C n D d k E l F Z i A
 (HF:derives G (frame Q J L n D d l F)) (HH:derives G (ArithmeticFusedSpineImages.images N k Z))
 (BI:derives G (Le (Succ i) k))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.witness P Q N L r m C n D d l F Z i A)):
 derives G (ArithmeticJointEnvironment.witness O N J L r k E l F Z i A).
Proof.
 pose proof (push 2 L G _ HF) as PF;unfold raise in PF;rewrite frame_ren in PF.
 pose proof (push 2 L G _ HH) as PH;unfold raise in PH;rewrite ArithmeticFusedSpineImages.images_ren in PH.
 pose proof (push 2 L G _ BI) as PI.
 unfold ArithmeticJointEnvironment.witness,ArithmeticSupportedEnvironmentSyntax.witness in *.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (value _ (up_parameters 2 O) (tu 2 P) (tu 2 Q) (up_parameters 2 N) (up_parameters 2 J)
 (up 2 L) (up 2 r) (up 2 m) (up 2 C) (up 2 n) (up 2 D) (up 2 d) (up 2 k) (up 2 E) (up 2 l) (up 2 F) (up 2 Z) (up 2 i) (up 2 A) (Var 1) (Var 0));
 [relax PF|relax PH|relax PI| | |apply here].
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 1 ltac:(lia)).
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 0 ltac:(lia)).
Defined.
Definition entries G O P Q N J L r m C n D d k E l F Z
 (HF:derives G (frame Q J L n D d l F)) (HH:derives G (ArithmeticFusedSpineImages.images N k Z))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.entries O P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticJointEnvironment.entries O N J L r k E l F Z).
Proof.
 pose proof (push 2 (syntax_bound O) G _ HF) as PF;unfold raise in PF;rewrite frame_ren in PF.
 pose proof (push 2 (syntax_bound O) G _ HH) as PH;unfold raise in PH;rewrite ArithmeticFusedSpineImages.images_ren in PH.
 pose proof (push 2 (syntax_bound O) G _ HE) as PE;unfold raise in PE;rewrite ArithmeticSupportedEnvironmentSyntax.entries_rename in PE.
 apply introduce,imp_intro,imp_intro.
 eapply (witness _ (up_parameters 2 O) (tu 2 P) (tu 2 Q) (up_parameters 2 N) (up_parameters 2 J)
 (up 2 L) (up 2 r) (up 2 m) (up 2 C) (up 2 n) (up 2 D) (up 2 d) (up 2 k) (up 2 E) (up 2 l) (up 2 F) (up 2 Z) (Var 1) (Var 0));
 [relax PF|relax PH|apply under,here|].
 eapply ArithmeticSupportedEnvironmentSyntax.use_entries;[relax PE|apply under,here|apply here].
Defined.
Definition environment G O P Q N J L r m C n D d k E l F Z
 (HF:derives G (frame Q J L n D d l F)) (HH:derives G (ArithmeticFusedSpineImages.images N k Z))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticJointEnvironment.environment O N J L r k E l F Z).
Proof. apply and_intro;[getH HE|apply and_intro;[getH HE|]].
 eapply entries;[exact HF|exact HH|do 2 eapply and_right;exact HE]. Defined.
End ArithmeticSupportedAtomicInterpretation.
Print Assumptions ArithmeticSupportedAtomicInterpretation.environment.
