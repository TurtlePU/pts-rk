(** Readiness for interpreting supported environments. All guards are
    explicit; the actual supported environment is a separate premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypedOffsetPrefix ArithmeticFixedOriginInterpretation.
Module ArithmeticSupportedEnvironmentFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition typing_limit l F L:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [l;F;L;L].
Lemma typing_limit_rename l F L f : rename_term f (typing_limit l F L)=
 typing_limit (rename_term f l) (rename_term f F) (rename_term f L).
Proof. unfold typing_limit,ArithmeticNormalizedProgram.query;rewrite invoke_rename;reflexivity. Qed.
Definition frame S P Q J L m C n D d k E l F:=And (ArithmeticHereditaryNormalSetup.conditions S) (And (ArithmeticTypingOffsetSetup.conditions P) (And (ArithmeticTypingOffsetSetup.conditions Q) (And (ArithmeticHereditaryNormalSetup.conditions J) (And (Le (ArithmeticTypingOffsetParameters.out_bound P) (ArithmeticHereditaryNormalSetup.syntax_bound S)) (And (Le (ArithmeticTypingOffsetParameters.out_aux_bound P) (ArithmeticHereditaryNormalSetup.normal_bound S)) (And (Le (ArithmeticTypingOffsetParameters.out_bound Q) (ArithmeticHereditaryNormalSetup.syntax_bound J)) (And (Le (ArithmeticTypingOffsetParameters.out_aux_bound Q) (ArithmeticHereditaryNormalSetup.normal_bound J)) (And (Le d (ArithmeticTypingOffsetParameters.amount P)) (And (Le d (ArithmeticTypingOffsetParameters.amount Q)) (And (Eq k (Add m d)) (And (Eq l (Add n d)) (And (ArithmeticTypedOffsetPrefix.state P m C d E) (And (ArithmeticTypedOffsetPrefix.state Q n D d F) (And (Le E (ArithmeticFixedOriginInterpretation.seed P)) (And (Le F (ArithmeticFixedOriginInterpretation.seed Q)) (Le (typing_limit l F L) (ArithmeticTypingOffsetParameters.out_aux_bound Q))))))))))))))))).
Lemma frame_rename S P Q J L m C n D d k E l F f : rename_formula f (frame S P Q J L m C n D d k E l F)=frame (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f J) (rename_term f L) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F).
Proof. unfold frame;cbn [rename_formula];rewrite !ArithmeticHereditaryNormalSetup.conditions_rename,
 !ArithmeticTypingOffsetSetup.conditions_rename,!ArithmeticTypedOffsetPrefix.state_rename,
 !ArithmeticFixedOriginInterpretation.seed_rename,typing_limit_rename;reflexivity. Qed.
Definition source_model G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (ArithmeticHereditaryNormalSetup.conditions S).
Proof. exact (and_left _ _ _ H). Defined.
Definition source_offsets G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (ArithmeticTypingOffsetSetup.conditions P).
Proof. eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_offsets G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (ArithmeticTypingOffsetSetup.conditions Q).
Proof. eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_model G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (ArithmeticHereditaryNormalSetup.conditions J).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_syntax G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le (ArithmeticTypingOffsetParameters.out_bound P) (ArithmeticHereditaryNormalSetup.syntax_bound S)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_normal G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound P) (ArithmeticHereditaryNormalSetup.normal_bound S)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_syntax G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le (ArithmeticTypingOffsetParameters.out_bound Q) (ArithmeticHereditaryNormalSetup.syntax_bound J)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_normal G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound Q) (ArithmeticHereditaryNormalSetup.normal_bound J)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_amount G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le d (ArithmeticTypingOffsetParameters.amount P)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_amount G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le d (ArithmeticTypingOffsetParameters.amount Q)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_depth G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Eq k (Add m d)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_depth G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Eq l (Add n d)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_prefix G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (ArithmeticTypedOffsetPrefix.state P m C d E).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_prefix G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (ArithmeticTypedOffsetPrefix.state Q n D d F).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition source_seed G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le E (ArithmeticFixedOriginInterpretation.seed P)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition target_seed G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le F (ArithmeticFixedOriginInterpretation.seed Q)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact (and_left _ _ _ H). Defined.
Definition typing_capacity G S P Q J L m C n D d k E l F (H:derives G (frame S P Q J L m C n D d k E l F)) : derives G (Le (typing_limit l F L) (ArithmeticTypingOffsetParameters.out_aux_bound Q)).
Proof. eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;eapply and_right in H;exact H. Defined.
End ArithmeticSupportedEnvironmentFrame.
