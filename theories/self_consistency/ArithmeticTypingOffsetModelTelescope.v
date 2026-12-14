(** Twenty-four acyclic least-model requests, including the actual
    positive direct-offset context operator. Every required certificate
    is constructed and its typing-setup guards are derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticPositiveModelTelescope ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticOffsetShiftProgram ArithmeticOffsetContextParameters ArithmeticOffsetContextSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions ArithmeticTypingOffsetModelConditions.
Module ArithmeticTypingOffsetModelTelescope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticPositiveModelTelescope.ArithmeticPositiveModelTelescope
 ArithmeticTypingOffsetLimits.ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions.ArithmeticTypingOffsetLimitActions.
Lemma conjunction_rename f A B : rename_formula f (And A B)=And (rename_formula f A) (rename_formula f B). Proof. reflexivity. Qed.
Definition requests C R N d W F:=[
 original (up 0 (scope C d W F));
 original (up 1 (standard_source C d W F));
 relative ArithmeticNormalizedProgram.program (up 2 (standard_source C d W F)) (Var 0) (Succ (up 2 (standard_source C d W F)));
 relative ArithmeticHeadPathProgram.program (up 3 (old_path C d W F)) (Var 0) (Succ (up 3 (standard_source C d W F)));
 relative ArithmeticStandardProgram.program (up 4 (old_path C d W F)) (Var 0) (Succ (up 4 (old_path C d W F)));
 original (up 5 (input C d W F));
 relative ArithmeticNormalizedProgram.program (up 6 (input C d W F)) (Var 0) (Succ (up 6 (input C d W F)));
 original (up 7 (offset C d W F));
 relative ArithmeticOffsetShiftProgram.program (up 8 (offset C d W F)) (Var 0) (Succ (up 8 (offset C d W F)));
 original (up 9 (raw C d W F));
 original (up 10 (compact_offset C d W F));
 relative ArithmeticOffsetShiftProgram.program (up 11 (compact_offset C d W F)) (Var 0) (Succ (up 11 (compact_offset C d W F)));
 original (up 12 (compact_shift C d W F));
 original (up 13 (compact_scope C d W F));
 original (up 14 (compact C d W F));
 original (up 15 (substitution_scope C d W F));
 original (up 16 (substitution_shift C d W F));
 original (up 17 (substitution_target C d W F));
 relative ArithmeticNormalizedProgram.program (up 18 (weak_aux C d W F)) (Var 0) (Succ (up 18 (substitution_target C d W F)));
 relative ArithmeticHeadPathProgram.program (up 19 (new_path C d W F)) (Var 0) (Succ (up 19 (weak_aux C d W F)));
 relative ArithmeticStandardProgram.program (up 20 (new_path C d W F)) (Var 0) (Succ (up 20 (new_path C d W F)));
 original (up 21 (output C d W F));
 relative ArithmeticNormalizedProgram.program (up 22 (output_aux C d W F)) (Var 0) (Succ (up 22 (output C d W F)));
 offset_context (ArithmeticTypingOffsetParameters.contexts
 (instance (up 23 C) (up 23 R) (up 23 N) (up 23 d) (up 23 W) (up 23 F)
 (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) Zero))].
Lemma context_instance_bound C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY I :
 ArithmeticOffsetContextParameters.context_bound (ArithmeticTypingOffsetParameters.contexts
 (instance C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY I))=context C d W F.
Proof. reflexivity. Qed.
Definition tables C R N d W F:=certificates (requests C R N d W F).
Definition frame_instance C R N d W F:=instance (up 24 C) (up 24 R) (up 24 N) (up 24 d) (up 24 W) (up 24 F)
 (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Ltac normalize_request H:=
 cbn [List.length] in H;unfold shift_term,up in H;
 repeat first [rewrite context_instance_bound in H|rewrite ArithmeticEquality.rename_term_comp in H|rewrite successor_rename in H|rewrite scope_rename in H|rewrite standard_source_rename in H|rewrite old_path_rename in H|rewrite input_rename in H|rewrite offset_rename in H|rewrite raw_rename in H|rewrite compact_offset_rename in H|rewrite compact_shift_rename in H|rewrite compact_scope_rename in H|rewrite compact_rename in H|rewrite substitution_scope_rename in H|rewrite substitution_shift_rename in H|rewrite substitution_target_rename in H|rewrite weak_aux_rename in H|rewrite new_path_rename in H|rewrite readback_rename in H|rewrite context_rename in H|rewrite output_rename in H|rewrite output_aux_rename in H|rewrite model_limit_rename in H|rewrite ArithmeticTypingOffsetParameters.contexts_rename in H|rewrite instance_rename in H|progress cbn [rename_term] in H].
Definition conditions_from_tables G C R N d W F
 (MR:derives G (raise 24 (ArithmeticCheckerFacts.model C R (Succ C))))
 (MN:derives G (raise 24 (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C))))
 (HT:derives G (tables C R N d W F)) :
 derives G (ArithmeticTypingOffsetSetup.conditions (frame_instance C R N d W F)).
Proof.
 unfold frame_instance;apply ArithmeticTypingOffsetModelConditions.from_models.
 - unfold raise in MR;rewrite ArithmeticCheckerFacts.model_rename in MR;exact MR.
 - unfold raise in MN;rewrite ArithmeticNormalizedFacts.model_rename in MN;exact MN.
 - pose proof HT as H;unfold tables,requests in H;apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 1 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 2 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 3 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 4 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 5 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 6 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 7 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 8 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 9 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 10 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 11 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 12 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 13 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 14 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 15 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 16 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 17 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 18 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 19 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 20 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 21 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 22 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 23 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite context_certificate,ArithmeticOffsetContextSyntax.model_rename in H.
   normalize_request H;exact H.
Defined.
Definition construct G C R N d W F : derives G (telescope (requests C R N d W F)).
Proof. apply ArithmeticPositiveModelTelescope.construct. Defined.
Definition with_models G C R N d W F A
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C)))
 (H:derives (ArithmeticTypingOffsetSetup.conditions (frame_instance C R N d W F)::
  ArithmeticPositiveModelTelescope.context (requests C R N d W F) G) (raise 24 A)) : derives G A.
Proof.
 eapply (ArithmeticPositiveModelTelescope.use_certificates G (requests C R N d W F) A).
 eapply imp_elim;[apply under;exact (imp_intro _ _ _ H)|].
 eapply conditions_from_tables;[apply under;exact (ArithmeticPositiveModelTelescope.push (requests C R N d W F) G _ MR)|
  apply under;exact (ArithmeticPositiveModelTelescope.push (requests C R N d W F) G _ MN)|apply here].
Defined.
Definition sentence:=alls 6 (telescope (requests (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 6 apply all_intro;apply construct. Defined.
End ArithmeticTypingOffsetModelTelescope.
Print Assumptions ArithmeticTypingOffsetModelTelescope.conditions_from_tables.
Print Assumptions ArithmeticTypingOffsetModelTelescope.with_models.
Print Assumptions ArithmeticTypingOffsetModelTelescope.universal.
