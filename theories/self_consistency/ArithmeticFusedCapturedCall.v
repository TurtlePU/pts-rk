(** Eliminate the actual fresh prefix and terminal model witnesses. The
    public captured-call result refers only to the compact worker and the
    already selected destination; no binder provider is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCompactChoice ArithmeticFusedZeroSelection
 ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroModelChoice ArithmeticFusedReentryCarrier ArithmeticFusedWorkerRow
 ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix
 ArithmeticFusedZeroPrefixReady ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.
Module ArithmeticFusedCapturedCall.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Definition target_wf s v:=ArithmeticFusedWorkerRow.wf (interpretation s) (depth v) (context v).
Lemma target_wf_ren s v f:rename_formula f (target_wf s v)=target_wf (move_setup f s) (move_frame f v).
Proof.
 unfold target_wf,ArithmeticFusedWorkerRow.wf;rewrite ArithmeticCheckerFacts.fact_rename.
 change (ArithmeticFusedWorkerRow.wf (rename_parameters f (interpretation s)) (rename_term f (depth v)) (rename_term f (context v))=
 ArithmeticFusedWorkerRow.wf (interpretation (move_setup f s)) (depth (move_frame f v)) (context (move_frame f v))).
 rewrite interp_ren;reflexivity.
Qed.
Definition normal_reason (from_type:bool) O k C t witness:=if from_type then
 ArithmeticTypedEnvironmentSyntax.typing O k C witness t else ArithmeticHereditaryNormalSyntax.normal O k t.
Lemma normal_reason_ren from_type O k C t witness f:rename_formula f (normal_reason from_type O k C t witness)=
 normal_reason from_type (rename_parameters f O) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f witness).
Proof. destruct from_type;[apply ArithmeticTypedEnvironmentSyntax.typing_rename|apply ArithmeticHereditaryNormalSyntax.normal_rename]. Qed.
Definition inputs_for from_type witness O S0 s v k C Env t A:=And (Le (width s) (bound s))
 (And (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s))
 (And (start s v) (And (Le (ArithmeticFusedZeroSelection.old O) (width s))
 (And (Le (Succ (Add (Succ (tick v)) (normal_bound O))) (duration s))
 (And (Le (normal_bound O) (remaining v)) (And (conditions O)
 (And (ArithmeticTypedEnvironmentSyntax.typing O k C t A)
 (And (normal_reason from_type O k C t witness)
 (And (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.target s v))
 (And (ArithmeticFusedClosureEnvironment.state O S0 (ArithmeticFusedCapturedPrefix.target s v) (worker s)
 (bound s) k C (depth v) (context v) Env) (target_wf s v))))))))))).
Definition inputs:=inputs_for false Zero.
Lemma inputs_for_ren from_type witness O S0 s v k C Env t A f:rename_formula f (inputs_for from_type witness O S0 s v k C Env t A)=inputs_for
 from_type (rename_term f witness)
 (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f A).
Proof.
 unfold inputs_for;cbn [rename_formula];rewrite ArithmeticFusedFutureCompactChoice.funded_ren,start_ren,
 ArithmeticFusedZeroSelectionActions.old_ren,conditions_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,
 normal_reason_ren,ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticFusedClosureEnvironment.state_ren,target_wf_ren,ArithmeticFusedCapturedPrefix.target_ren;reflexivity.
Qed.
Lemma inputs_ren O S0 s v k C Env t A f:rename_formula f (inputs O S0 s v k C Env t A)=inputs
 (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f A).
Proof. unfold inputs;rewrite inputs_for_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition at_models from_type witness G O S0 s v k C Env t A Rs Ns p Rt Nt Wt It
 (IN:derives G (inputs_for from_type witness O S0 s v k C Env t A))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p)))
 (MT:derives G (ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s)) Rt Nt Wt It)):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof.
 pose (FF:=ArithmeticFusedCapturedPrefix.phase O s v k C Rs Ns p Rt Nt Wt It).
 assert (MR:ArithmeticFusedZeroFrameLeaves.ready G FF).
 { eapply (ArithmeticFusedCapturedPrefix.ready G O s v k C);first [exact MP|exact MT|field IN]. }
 assert (NN:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticFusedZeroFrameSyntax.terminal FF) k t)).
 { destruct from_type.
   - exact (ArithmeticFusedZeroPrefixReady.classifier_normal G FF k C witness t MR ltac:(field IN)).
   - exact (ArithmeticFusedZeroPrefixReady.subject_normal G FF k t MR ltac:(field IN)). }
 exact (ArithmeticFusedCapturedPrefix.compact_normal G O s v k C t A
 ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN)
 ltac:(field IN) ltac:(field IN) ltac:(field IN) Rs Ns p MP Rt Nt Wt It MT S0 Env
 ltac:(field IN) ltac:(field IN) NN).
Defined.
Definition from_prefix_for from_type witness G O S0 s v k C Env t A Rs Ns p
 (IN:derives G (inputs_for from_type witness O S0 s v k C Env t A))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p))):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s))
 (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A)).
 intros J f mv Rt Nt Wt It MT space.
 rewrite ArithmeticFusedCapturedPrefix.answer_ren.
 pose proof (mv _ IN) as II;rewrite inputs_for_ren in II.
 pose proof (mv _ MP) as PP;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedCapturedPrefix.source_ren in PP.
 rewrite ArithmeticFusedReentryCarrier.terminal_ren,ArithmeticFusedCapturedNumerics.carrier_ren in MT.
 exact (at_models from_type (rename_term f witness) J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f k) (rename_term f C) (rename_term f Env)
 (rename_term f t) (rename_term f A) (rename_term f Rs) (rename_term f Ns) (fun i=>rename_term f (p i)) Rt Nt Wt It II PP MT).
Defined.
Definition total_for from_type witness G O S0 s v k C Env t A (IN:derives G (inputs_for from_type witness O S0 s v k C Env t A)):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof.
 apply (ArithmeticFusedZeroModelChoice.offset G (ArithmeticFusedZeroSelection.old O) (normal_bound O)
 (ArithmeticFusedCapturedNumerics.helpers O s v) (ArithmeticFusedCapturedNumerics.data O s v)
 (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A)).
 intros J f mv Rs Ns p MP.
 rewrite ArithmeticFusedCapturedPrefix.answer_ren.
 pose proof (mv _ IN) as II;rewrite inputs_for_ren in II.
 rewrite ArithmeticFusedZeroSelectionActions.old_ren,ArithmeticFusedCapturedNumerics.helpers_ren,
 ArithmeticFusedCapturedNumerics.data_ren in MP.
 exact (from_prefix_for from_type (rename_term f witness) J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f k) (rename_term f C) (rename_term f Env)
 (rename_term f t) (rename_term f A) Rs Ns p II MP).
Defined.
Definition from_prefix G O S0 s v k C Env t A Rs Ns p
 (IN:derives G (inputs O S0 s v k C Env t A))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p))):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof. exact (from_prefix_for false Zero G O S0 s v k C Env t A Rs Ns p IN MP). Defined.
Definition total G O S0 s v k C Env t A (IN:derives G (inputs O S0 s v k C Env t A)):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof. exact (total_for false Zero G O S0 s v k C Env t A IN). Defined.
Definition total_type G O S0 s v k C Env witness t A
 (IN:derives G (inputs_for true witness O S0 s v k C Env t A)):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof. exact (total_for true witness G O S0 s v k C Env t A IN). Defined.
End ArithmeticFusedCapturedCall.
Print Assumptions ArithmeticFusedCapturedCall.total.
Print Assumptions ArithmeticFusedCapturedCall.total_type.
