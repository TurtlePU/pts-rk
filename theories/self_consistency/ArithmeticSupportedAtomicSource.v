(** Reindex an atomic environment at another original source prefix. The
    actual lookup, replacement and destination support stay unchanged;
    its source-classifier obligation is vacuous for every stored image. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedSpineImages.
Module ArithmeticSupportedAtomicSource.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSupportedEnvironmentSyntax.ArithmeticSupportedEnvironmentSyntax.
Definition value G P P' Q K L r m C n D d l F Z k i A u V
 (IM:derives G (ArithmeticFusedSpineImages.images K k Z)) (HI:derives G (Le (Succ i) k))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.value P Q K L r m C n D d l F Z i A u V)):
 derives G (ArithmeticSupportedEnvironmentSyntax.value P' Q K L r m C n D d l F Z i A u V).
Proof.
 apply and_intro;[exact (and_left _ _ _ H)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ H))|]].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))|].
 apply imp_intro,false_elim;eapply imp_elim.
 - apply under;exact (ArithmeticFusedSpineImages.use G K k Z i u IM HI (and_left _ _ _ H)).
 - apply here.
Defined.
Definition witness G P P' Q K L r m C n D d l F Z k i A
 (IM:derives G (ArithmeticFusedSpineImages.images K k Z)) (HI:derives G (Le (Succ i) k))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.witness P Q K L r m C n D d l F Z i A)):
 derives G (ArithmeticSupportedEnvironmentSyntax.witness P' Q K L r m C n D d l F Z i A).
Proof.
 pose proof (push 2 L G _ IM) as PM;unfold raise in PM;rewrite ArithmeticFusedSpineImages.images_ren in PM.
 pose proof (push 2 L G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 unfold ArithmeticSupportedEnvironmentSyntax.witness in *.
 eapply ArithmeticBoundedBlockMapping.map_block;[eapply value;[relax PM|relax PI|apply here]|exact H].
Defined.
Definition entries G O P P' Q K L r m C n D d k E l F Z
 (IM:derives G (ArithmeticFusedSpineImages.images K k Z))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.entries O P Q K L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.entries O P' Q K L r m C n D d k E l F Z).
Proof.
 pose proof (push 2 (syntax_bound O) G _ IM) as PM;unfold raise in PM;rewrite ArithmeticFusedSpineImages.images_ren in PM.
 pose proof (push 2 (syntax_bound O) G _ H) as PH;unfold raise in PH;rewrite entries_rename in PH.
 apply introduce,imp_intro,imp_intro;eapply witness;[relax PM|apply under,here|].
 eapply use_entries;[relax PH|apply under,here|apply here].
Defined.
Definition environment G O P P' Q K L r m C n D d k E l F Z
 (IM:derives G (ArithmeticFusedSpineImages.images K k Z))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q K L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.environment O P' Q K L r m C n D d k E l F Z).
Proof. apply and_intro;[exact (and_left _ _ _ H)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ H))|]].
 eapply entries;[exact IM|exact (and_right _ _ _ (and_right _ _ _ H))]. Defined.
End ArithmeticSupportedAtomicSource.
Print Assumptions ArithmeticSupportedAtomicSource.environment.
