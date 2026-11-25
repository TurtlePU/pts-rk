(** The seventeen actual least models required by bounded worker transport.
    All requests use explicit acyclic carriers and actual earlier table witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticFiniteSetActions ArithmeticRelativeModelTelescope ArithmeticHereditaryNormalSetup ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions ArithmeticBoundedWorkerModelConditions ArithmeticHereditaryProgram ArithmeticOffsetShiftProgram ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentMapProgram ArithmeticVariableEnvironmentProgram ArithmeticPairEnvelope.
Module ArithmeticBoundedWorkerModelTelescope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticRelativeModelTelescope.ArithmeticRelativeModelTelescope ArithmeticBoundedWorkerLimits.ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions.ArithmeticBoundedWorkerLimitActions.
Lemma conjunction_rename f A B : rename_formula f (And A B)=And (rename_formula f A) (rename_formula f B). Proof. reflexivity. Qed.
Definition requests Q L:=[
 Original (up 0 (scope_limit Q));
 Original (up 1 (lift_base Q L));
 Relative ArithmeticHereditaryProgram.program (up 2 (data_worker Q L)) (Var 0) (Succ (up 2 (lift_base Q L)));
 Original (up 3 (lift_offset Q L));
 Relative ArithmeticOffsetShiftProgram.program (up 4 (lift_offset Q L)) (Var 0) (Succ (up 4 (lift_offset Q L)));
 Original (up 5 (lift_completion Q L));
 Relative ArithmeticHereditaryProgram.program (up 6 (lift_completion Q L)) (Var 0) (Succ (up 6 (lift_completion Q L)));
 Relative ArithmeticOffsetEnvironmentProgram.program (up 7 (lift_map Q L)) (Var 2) (Succ (up 7 (lift_offset Q L)));
 Relative ArithmeticOffsetEnvironmentProgram.program (up 8 (lift_append Q L)) Zero Zero;
 Relative ArithmeticHereditaryProgram.program (up 9 (lift_target Q L)) (Var 3) (Succ (up 9 (lift_completion Q L)));
 Relative ArithmeticVariableEnvironmentProgram.program (up 10 (lift_completion Q L)) (Var 4) (Succ (up 10 (lift_completion Q L)));
 Original (up 11 (syntax_limit Q L));
 Relative ArithmeticHereditaryProgram.program (up 12 (data_worker Q L)) (Var 0) (Succ (up 12 (syntax_limit Q L)));
 Original (up 13 (completion_limit Q L));
 Relative ArithmeticEnvironmentMapProgram.program (up 14 (map_limit Q L)) (Var 0) (Succ (up 14 (completion_limit Q L)));
 Relative ArithmeticHereditaryProgram.program (up 15 (lookup_limit Q L)) (Var 3) (Succ (up 15 (syntax_limit Q L)));
 Relative ArithmeticHereditaryProgram.program (up 16 (destination Q L)) (Var 2) (Succ (up 16 (completion_limit Q L)))].
Definition tables Q L:=certificates (requests Q L).
Definition frame_instance Q L:=instance (ArithmeticHereditaryNormalSetup.up_parameters 17 Q) (up 17 L)
 (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Ltac normalize_request H :=
 cbn [List.length map_request] in H;
 unfold shift_term,up in H;
 repeat first [rewrite ArithmeticEquality.rename_term_comp in H|rewrite successor_rename in H|rewrite scope_limit_rename in H|rewrite lift_base_rename in H|rewrite data_worker_rename in H|rewrite lift_offset_rename in H|rewrite lift_completion_rename in H|rewrite lift_map_rename in H|rewrite lift_append_rename in H|rewrite lift_target_rename in H|rewrite syntax_limit_rename in H|rewrite completion_limit_rename in H|rewrite map_limit_rename in H|rewrite lookup_limit_rename in H|rewrite destination_rename in H|progress cbn [rename_term] in H].
Definition conditions_from_tables G Q L
 (HQ:derives G (raise 17 (ArithmeticHereditaryNormalSetup.conditions Q)))
 (HL:derives G (raise 17 (ArithmeticPairEnvelope.envelope L (source_size Q))))
 (HT:derives G (tables Q L)) : derives G (ArithmeticBoundedWorkerSetup.conditions (frame_instance Q L)).
Proof.
 unfold frame_instance;apply ArithmeticBoundedWorkerModelConditions.from_models.
 - unfold raise in HQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in HQ;exact HQ.
 - exact HL.
 - pose proof HT as H;unfold tables,requests in H;apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 1 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 2 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 3 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 4 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 5 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 6 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 7 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 8 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 9 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 10 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 11 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 12 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 13 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 14 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 15 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 16 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename,ArithmeticRelativeModelTelescope.certificate_rename in H.
   apply and_right in H.
   normalize_request H;exact H.
Defined.
Definition construct G Q L : derives G (telescope (requests Q L)).
Proof. apply ArithmeticRelativeModelTelescope.construct. Defined.
End ArithmeticBoundedWorkerModelTelescope.
Print Assumptions ArithmeticBoundedWorkerModelTelescope.conditions_from_tables.
Print Assumptions ArithmeticBoundedWorkerModelTelescope.construct.
