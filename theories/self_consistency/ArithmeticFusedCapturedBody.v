(** Body and dependent codomain use the SAME allocated prefix and terminal
    models, captured environment and fixed numerical reservation. Codomain
    normality is derived from original body typing in the terminal model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedFutureFrameEntries
 ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroModelChoice ArithmeticFusedReentryCarrier
 ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedCall ArithmeticFusedZeroSortedResult ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedCapturedBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Definition inputs O S0 s v k C Env t B b:=And (ArithmeticFusedCapturedCall.inputs O S0 s v k C Env t B)
 (ArithmeticTypedEnvironmentSyntax.typing O k C B (sort b)).
Definition answers O s v k C Env t B b:=And (ArithmeticFusedCapturedPrefix.answer O s v k C Env t B)
 (ArithmeticFusedCapturedPrefix.answer O s v k C Env B (sort b)).
Lemma inputs_ren O S0 s v k C Env t B b f:rename_formula f (inputs O S0 s v k C Env t B b)=inputs
 (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0) (move_setup f s) (move_frame f v)
 (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f B) (rename_term f b).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticFusedCapturedCall.inputs_ren,
 ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma answers_ren O s v k C Env t B b f:rename_formula f (answers O s v k C Env t B b)=answers
 (rename_parameters f O) (move_setup f s) (move_frame f v) (rename_term f k) (rename_term f C)
 (rename_term f Env) (rename_term f t) (rename_term f B) (rename_term f b).
Proof. unfold answers;cbn [rename_formula];rewrite !ArithmeticFusedCapturedPrefix.answer_ren,
 ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition codomain_inputs G O S0 s v k C Env t B b (H:derives G (inputs O S0 s v k C Env t B b)):
 derives G (ArithmeticFusedCapturedCall.inputs_for true t O S0 s v k C Env B (sort b)).
Proof. pose proof (and_left _ _ _ H) as BODY;pose proof (and_right _ _ _ H) as CODE.
 unfold ArithmeticFusedCapturedCall.inputs_for;do 11 (apply and_intro;[first [exact CODE|field BODY]|]);field BODY.
Defined.
Definition at_models G O S0 s v k C Env t B b Rs Ns p Rt Nt Wt It
 (IN:derives G (inputs O S0 s v k C Env t B b))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p)))
 (MT:derives G (ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s)) Rt Nt Wt It)):
 derives G (answers O s v k C Env t B b).
Proof.
 apply and_intro.
 - exact (ArithmeticFusedCapturedCall.at_models false Zero G O S0 s v k C Env t B Rs Ns p Rt Nt Wt It (and_left _ _ _ IN) MP MT).
 - exact (ArithmeticFusedCapturedCall.at_models true t G O S0 s v k C Env B (sort b) Rs Ns p Rt Nt Wt It (codomain_inputs _ _ _ _ _ _ _ _ _ _ _ IN) MP MT).
Defined.
Definition from_prefix G O S0 s v k C Env t B b Rs Ns p
 (IN:derives G (inputs O S0 s v k C Env t B b))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.source O s v Rs Ns p))):
 derives G (answers O s v k C Env t B b).
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s))
 (answers O s v k C Env t B b)).
 intros J f mv Rt Nt Wt It MT space;rewrite answers_ren.
 pose proof (mv _ IN) as II;rewrite inputs_ren in II.
 pose proof (mv _ MP) as PP;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedCapturedPrefix.source_ren in PP.
 rewrite ArithmeticFusedReentryCarrier.terminal_ren,ArithmeticFusedCapturedNumerics.carrier_ren in MT.
 exact (at_models J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0) (move_setup f s) (move_frame f v)
 (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f B) (rename_term f b)
 (rename_term f Rs) (rename_term f Ns) (fun i=>rename_term f (p i)) Rt Nt Wt It II PP MT).
Defined.
Definition total G O S0 s v k C Env t B b (IN:derives G (inputs O S0 s v k C Env t B b)):
 derives G (answers O s v k C Env t B b).
Proof.
 apply (ArithmeticFusedZeroModelChoice.offset G (ArithmeticFusedZeroSelection.old O) (normal_bound O)
 (ArithmeticFusedCapturedNumerics.helpers O s v) (ArithmeticFusedCapturedNumerics.data O s v) (answers O s v k C Env t B b)).
 intros J f mv Rs Ns p MP;rewrite answers_ren.
 pose proof (mv _ IN) as II;rewrite inputs_ren in II.
 rewrite ArithmeticFusedZeroSelectionActions.old_ren,ArithmeticFusedCapturedNumerics.helpers_ren,ArithmeticFusedCapturedNumerics.data_ren in MP.
 exact (from_prefix J (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S0) (move_setup f s) (move_frame f v)
 (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f B) (rename_term f b) Rs Ns p II MP).
Defined.
Definition result O s v k C Env t B b:=ArithmeticFusedZeroSortedResult.result (interpretation s)
 (ArithmeticWorkerConstructionSetup.source (worker s)) (ArithmeticFusedCapturedNumerics.width O s)
 k C (depth v) (context v) Env t B b.
Definition sorted G O S0 s v k C Env t B b (IN:derives G (inputs O S0 s v k C Env t B b)):
 derives G (result O s v k C Env t B b).
Proof.
 pose proof (total _ _ _ _ _ _ _ _ _ _ _ IN) as P.
 pose proof (and_left _ _ _ IN) as BODY.
 assert (ST:derives G (start s v)) by (field BODY).
 exact (ArithmeticFusedZeroSortedResult.join G (interpretation s) (ArithmeticWorkerConstructionSetup.source (worker s))
 (ArithmeticFusedCapturedNumerics.width O s) k C (depth v) (context v) Env t B b
 (ArithmeticFusedCapturedNumerics.worker_conditions G s v ST) (and_left _ _ _ P) (and_right _ _ _ P)).
Defined.
End ArithmeticFusedCapturedBody.
Print Assumptions ArithmeticFusedCapturedBody.total.
Print Assumptions ArithmeticFusedCapturedBody.sorted.
