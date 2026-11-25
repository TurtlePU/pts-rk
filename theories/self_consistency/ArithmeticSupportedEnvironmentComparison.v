(** Forget retained-only origins while keeping the very same bounded
    lookup/replacement witnesses and source classifier certificates. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingSupportSelection ArithmeticSupportedEnvironmentSyntax.
Module ArithmeticSupportedEnvironmentComparison.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition value retained G P Q N L r m C n D d l F Z i A u V
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.value_for retained P Q N L r m C n D d l F Z i A u V)):
 derives G (ArithmeticSupportedEnvironmentSyntax.value P Q N L r m C n D d l F Z i A u V).
Proof. apply and_intro;[field H|apply and_intro;[field H|apply and_intro;[|field H]]].
 eapply (ArithmeticTypingSupportSelection.forget retained);field H.
Defined.
Definition witness retained G P Q N L r m C n D d l F Z i A
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.witness_for retained P Q N L r m C n D d l F Z i A)):
 derives G (ArithmeticSupportedEnvironmentSyntax.witness P Q N L r m C n D d l F Z i A).
Proof.
 unfold ArithmeticSupportedEnvironmentSyntax.witness,ArithmeticSupportedEnvironmentSyntax.witness_for in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 L);[|exact H].
 eapply value;apply here.
Defined.
Definition entries retained G S P Q N L r m C n D d k E l F Z
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.entries_for retained S P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.entries S P Q N L r m C n D d k E l F Z).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ H) as hh;unfold raise in hh;
 rewrite (ArithmeticSupportedEnvironmentSyntax.entries_rename_for retained) in hh.
 apply introduce,imp_intro,imp_intro;eapply witness.
 eapply (ArithmeticSupportedEnvironmentSyntax.use_entries_for retained);
 [apply under,under;exact hh|apply under,here|apply here].
Defined.
Definition environment retained G S P Q N L r m C n D d k E l F Z
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.environment_for retained S P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.environment S P Q N L r m C n D d k E l F Z).
Proof. apply and_intro;[field H|apply and_intro;[field H|]].
 eapply entries;field H.
Defined.
End ArithmeticSupportedEnvironmentComparison.
Print Assumptions ArithmeticSupportedEnvironmentComparison.environment.
