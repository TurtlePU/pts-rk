(** Eliminate the actual fresh prefix and terminal model witnesses. The
    public captured-call result refers only to the compact worker and the
    already selected destination; no binder provider is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCompactChoice ArithmeticFusedZeroSelection
 ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroModelChoice ArithmeticFusedReentryCarrier ArithmeticFusedWorkerRow
 ArithmeticFusedCapturedCall ArithmeticWorkerConstructionSetup ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix
 ArithmeticFusedZeroPrefixReady ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves
 ArithmeticWorkerBodyParallelResetGrade ArithmeticBinaryConstructors ArithmeticCheckerProgram.
Module ArithmeticFusedCapturedIndexCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Definition core from_type witness O S0 s v q k C Env t A:=And (Le (width s) (bound s))
 (And (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s))
 (And (start s v) (And (Le (ArithmeticFusedZeroSelection.old O) (width s))
 (And (Le (Succ (Add (Succ (tick v)) (normal_bound O))) (duration s))
 (And (Le (normal_bound O) (remaining v)) (And (conditions O)
 (And (ArithmeticTypedEnvironmentSyntax.typing O k C t A)
 (And (ArithmeticFusedCapturedCall.normal_reason from_type O k C t witness)
 (And (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.target s v))
 (And (ArithmeticFusedClosureEnvironment.state_index_at O S0 (ArithmeticFusedCapturedPrefix.target s v) (ArithmeticWorkerConstructionSetup.source (worker s))
 (bound s) q k C (depth v) (context v) Env) (ArithmeticFusedCapturedCall.target_wf s v))))))))))).
Lemma core_ren from_type witness O S0 s v q k C Env t A f:rename_formula f (core from_type witness O S0 s v q k C Env t A)=core
 from_type (rename_term f witness)
 (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f A).
Proof.
 unfold core;cbn [rename_formula];rewrite ArithmeticFusedFutureCompactChoice.funded_ren,start_ren,
 ArithmeticFusedZeroSelectionActions.old_ren,conditions_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticFusedCapturedCall.normal_reason_ren,ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticFusedClosureEnvironment.state_index_at_ren,ArithmeticFusedCapturedCall.target_wf_ren,ArithmeticFusedCapturedPrefix.target_ren;reflexivity.
Qed.
Definition inputs from_type witness O S0 s v q k C Env t A:=And (Le q (bound s)) (core from_type witness O S0 s v q k C Env t A).
Lemma inputs_ren from_type witness O S0 s v q k C Env t A f:rename_formula f (inputs from_type witness O S0 s v q k C Env t A)=
 inputs from_type (rename_term f witness) (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f A).
Proof. unfold inputs;cbn [rename_formula];rewrite core_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition at_models from_type witness G O S0 s v q k C Env t A Rs Ns p Rt Nt Wt It
 (IN:derives G (inputs from_type witness O S0 s v q k C Env t A))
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
 exact (ArithmeticFusedCapturedPrefix.compact_normal_index G O s v k C t A
 ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN)
 ltac:(field IN) ltac:(field IN) ltac:(field IN) Rs Ns p MP Rt Nt Wt It MT S0 Env q ltac:(field IN)
 ltac:(field IN) ltac:(field IN) NN).
Defined.
Definition from_prefix_for from_type witness G O S0 s v q k C Env t A Rs Ns p
 (IN:derives G (inputs from_type witness O S0 s v q k C Env t A))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p))):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s))
 (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A)).
 intros J f mv Rt Nt Wt It MT space.
 rewrite ArithmeticFusedCapturedPrefix.answer_ren.
 pose proof (mv _ IN) as II;rewrite inputs_ren in II.
 pose proof (mv _ MP) as PP;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedCapturedPrefix.source_ren in PP.
 rewrite ArithmeticFusedReentryCarrier.terminal_ren,ArithmeticFusedCapturedNumerics.carrier_ren in MT.
 exact (at_models from_type (rename_term f witness) J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f Env)
 (rename_term f t) (rename_term f A) (rename_term f Rs) (rename_term f Ns) (fun i=>rename_term f (p i)) Rt Nt Wt It II PP MT).
Defined.
Definition total_for from_type witness G O S0 s v q k C Env t A (IN:derives G (inputs from_type witness O S0 s v q k C Env t A)):
 derives G (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A).
Proof.
 apply (ArithmeticFusedZeroModelChoice.offset G (ArithmeticFusedZeroSelection.old O) (normal_bound O)
 (ArithmeticFusedCapturedNumerics.helpers O s v) (ArithmeticFusedCapturedNumerics.data O s v)
 (ArithmeticFusedCapturedPrefix.answer O s v k C Env t A)).
 intros J f mv Rs Ns p MP.
 rewrite ArithmeticFusedCapturedPrefix.answer_ren.
 pose proof (mv _ IN) as II;rewrite inputs_ren in II.
 rewrite ArithmeticFusedZeroSelectionActions.old_ren,ArithmeticFusedCapturedNumerics.helpers_ren,
 ArithmeticFusedCapturedNumerics.data_ren in MP.
 exact (from_prefix_for from_type (rename_term f witness) J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f Env)
 (rename_term f t) (rename_term f A) Rs Ns p II MP).
Defined.
(** The actual target classification recovers the ORIGINAL small-observer
    grades. Fresh prefix and terminal tables are eliminated internally. *)
Definition rank_at_models G O S0 s v q k C Env t A ann body r X Z Rs Ns p Rt Nt Wt It
 (IN:derives G (inputs false Zero O S0 s v q k C Env t A))
 (EQ:derives G (Eq t (ArithmeticCheckerProgram.binary TLam ann body)))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticWorkerConstructionSetup.source (worker s)) Zero
 (depth v) Env A (ArithmeticCheckerProgram.binary TPi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v)
 (ArithmeticCheckerProgram.binary TPi X Z)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p)))
 (MT:derives G (ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s)) Rt Nt Wt It)):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body A r).
Proof.
 eapply (ArithmeticFusedCapturedPrefix.lambda_rank_compact_index G O s v k C t A
 ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN)
 ltac:(field IN) ltac:(field IN) ltac:(field IN) Rs Ns p MP Rt Nt Wt It MT S0 Env q ltac:(field IN)
 ltac:(field IN) ltac:(field IN) ann body r X Z EQ ltac:(field IN) R CL).
Defined.
Definition rank_from_prefix G O S0 s v q k C Env t A ann body r X Z Rs Ns p
 (IN:derives G (inputs false Zero O S0 s v q k C Env t A))
 (EQ:derives G (Eq t (ArithmeticCheckerProgram.binary TLam ann body)))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticWorkerConstructionSetup.source (worker s)) Zero
 (depth v) Env A (ArithmeticCheckerProgram.binary TPi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v)
 (ArithmeticCheckerProgram.binary TPi X Z)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p))):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body A r).
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s))
 (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body A r)).
 intros J f mv Rt Nt Wt It MT space.
 rewrite ArithmeticWorkerBodyParallelResetGrade.exposed_rename.
 pose proof (mv _ IN) as II;rewrite inputs_ren in II.
 pose proof (mv _ EQ) as EE;cbn [rename_formula] in EE;rewrite ArithmeticBinaryConstructors.binary_rename in EE.
 pose proof (mv _ R) as RR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in RR.
 pose proof (mv _ CL) as CC;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename,ArithmeticBinaryConstructors.binary_rename,interp_ren in CC.
 pose proof (mv _ MP) as PP;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedCapturedPrefix.source_ren in PP.
 rewrite ArithmeticFusedReentryCarrier.terminal_ren,ArithmeticFusedCapturedNumerics.carrier_ren in MT.
 exact (rank_at_models J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f Env)
 (rename_term f t) (rename_term f A) (rename_term f ann) (rename_term f body) (rename_term f r) (rename_term f X) (rename_term f Z)
 (rename_term f Rs) (rename_term f Ns) (fun i=>rename_term f (p i)) Rt Nt Wt It II EE RR CC PP MT).
Defined.
Definition rank_total G O S0 s v q k C Env t A ann body r X Z
 (IN:derives G (inputs false Zero O S0 s v q k C Env t A))
 (EQ:derives G (Eq t (ArithmeticCheckerProgram.binary TLam ann body)))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticWorkerConstructionSetup.source (worker s)) Zero
 (depth v) Env A (ArithmeticCheckerProgram.binary TPi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v)
 (ArithmeticCheckerProgram.binary TPi X Z))):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body A r).
Proof.
 apply (ArithmeticFusedZeroModelChoice.offset G (ArithmeticFusedZeroSelection.old O) (normal_bound O)
 (ArithmeticFusedCapturedNumerics.helpers O s v) (ArithmeticFusedCapturedNumerics.data O s v)
 (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body A r)).
 intros J f mv Rs Ns p MP.
 rewrite ArithmeticWorkerBodyParallelResetGrade.exposed_rename.
 pose proof (mv _ IN) as II;rewrite inputs_ren in II.
 pose proof (mv _ EQ) as EE;cbn [rename_formula] in EE;rewrite ArithmeticBinaryConstructors.binary_rename in EE.
 pose proof (mv _ R) as RR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in RR.
 pose proof (mv _ CL) as CC;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename,ArithmeticBinaryConstructors.binary_rename,interp_ren in CC.
 rewrite ArithmeticFusedZeroSelectionActions.old_ren,ArithmeticFusedCapturedNumerics.helpers_ren,
 ArithmeticFusedCapturedNumerics.data_ren in MP.
 exact (rank_from_prefix J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0)
 (move_setup f s) (move_frame f v) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f Env)
 (rename_term f t) (rename_term f A) (rename_term f ann) (rename_term f body) (rename_term f r) (rename_term f X) (rename_term f Z)
 Rs Ns p II EE RR CC MP).
Defined.
End ArithmeticFusedCapturedIndexCall.
Print Assumptions ArithmeticFusedCapturedIndexCall.total_for.
Print Assumptions ArithmeticFusedCapturedIndexCall.rank_total.
