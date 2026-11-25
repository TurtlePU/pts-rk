(** Enlarge only the witness allowance of a supported environment. Its
    original typings, prefix worlds and actual worker facts stay literal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedBlockEnlargement
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticPrefixVariableSyntax ArithmeticPrefixTypingSupport
 ArithmeticSupportedEnvironmentSyntax.
Module ArithmeticSupportedEnvironmentWidth.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSupportedEnvironmentSyntax.ArithmeticSupportedEnvironmentSyntax.
Definition support G Q L B n D d l F u V (HB:derives G (Le L B))
 (H:derives G (ArithmeticPrefixTypingSupport.support Q L n D d l F u V)):
 derives G (ArithmeticPrefixTypingSupport.support Q B n D d l F u V).
Proof.
 unfold ArithmeticPrefixTypingSupport.support in *;eapply or_elim;[exact H|apply or_left,here|].
 apply or_right;eapply or_elim;[apply here|apply or_left|apply or_right,here].
 unfold ArithmeticPrefixVariableSyntax.entry;eapply ArithmeticBoundedBlockEnlargement.widen;[relax HB|apply here].
Defined.
Definition value G P Q N L B r m C n D d l F Z i A u V (HB:derives G (Le L B))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.value P Q N L r m C n D d l F Z i A u V)):
 derives G (ArithmeticSupportedEnvironmentSyntax.value P Q N B r m C n D d l F Z i A u V).
Proof.
 apply and_intro;[exact (and_left _ _ _ H)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ H))|]].
 apply and_intro;[eapply support;[exact HB|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))]|
 exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))].
Defined.
Definition witness G P Q N L B r m C n D d l F Z i A (HB:derives G (Le L B))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.witness P Q N L r m C n D d l F Z i A)):
 derives G (ArithmeticSupportedEnvironmentSyntax.witness P Q N B r m C n D d l F Z i A).
Proof.
 pose proof (push 2 L G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold ArithmeticSupportedEnvironmentSyntax.witness in *.
 eapply ArithmeticBoundedBlockEnlargement.widen;[exact HB|].
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 eapply value;[relax PB|apply here].
Defined.
Definition entries G O P Q N L B r m C n D d k E l F Z (HB:derives G (Le L B))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.entries O P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.entries O P Q N B r m C n D d k E l F Z).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound O) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound O) G _ H) as PH;unfold raise in PH;rewrite entries_rename in PH.
 apply introduce,imp_intro,imp_intro;eapply witness;[relax PB|].
 eapply use_entries;[relax PH|apply under,here|apply here].
Defined.
Definition environment G O P Q N L B r m C n D d k E l F Z (HB:derives G (Le L B))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q N B r m C n D d k E l F Z).
Proof. apply and_intro;[exact (and_left _ _ _ H)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ H))|]].
 eapply entries;[exact HB|exact (and_right _ _ _ (and_right _ _ _ H))]. Defined.
End ArithmeticSupportedEnvironmentWidth.
Print Assumptions ArithmeticSupportedEnvironmentWidth.environment.
