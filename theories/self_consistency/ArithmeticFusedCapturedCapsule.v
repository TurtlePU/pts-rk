(** A returned closure keeps the same actual witnesses, classifier envelopes
    and physical index credit. This finite bounded packet is suitable for
    selective lambda-image memory; it assumes no future call result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBoundedBlockMapping
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup
 ArithmeticFusedRetainedClosure ArithmeticFusedClosureEnvironment ArithmeticFusedClosureClassifiers ArithmeticFusedClosureIndex
 ArithmeticFusedCapturedIndexReturn ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix ArithmeticFusedFutureFrameEntries.
Module ArithmeticFusedCapturedCapsule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition point O K J P Q m q tick k C n D E t B b r u V:=And
 (ArithmeticFusedRetainedClosure.point O K J P Q m q k C n D E t B b r u V)
 (And (ArithmeticFusedClosureClassifiers.all O K m q k C n E) (ArithmeticFusedClosureIndex.live q k tick)).
Definition result O K J P Q m q tick L k C n D E t B b r:=exists_block 2 L
 (point (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
 (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
 (up 2 m) (up 2 q) (up 2 tick) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 B) (up 2 b) (up 2 r) (Var 1) (Var 0)).
Lemma point_ren O K J P Q m q tick k C n D E t B b r u V f:rename_formula f (point O K J P Q m q tick k C n D E t B b r u V)=point
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f q) (rename_term f tick) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f r) (rename_term f u) (rename_term f V).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedRetainedClosure.point_ren,ArithmeticFusedClosureClassifiers.all_ren,ArithmeticFusedClosureIndex.live_ren;reflexivity. Qed.
Lemma result_ren O K J P Q m q tick L k C n D E t B b r f:rename_formula f (result O K J P Q m q tick L k C n D E t B b r)=result
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f q) (rename_term f tick) (rename_term f L) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f r).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_sub O K J P Q m q tick k C n D E t B b r u V f:subst_formula f (point O K J P Q m q tick k C n D E t B b r u V)=point
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f q) (subst_term f tick) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b) (subst_term f r) (subst_term f u) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedRetainedClosure.point_sub,ArithmeticFusedClosureClassifiers.all_sub,ArithmeticFusedClosureIndex.live_sub;reflexivity. Qed.
Lemma result_sub O K J P Q m q tick L k C n D E t B b r f:subst_formula f (result O K J P Q m q tick L k C n D E t B b r)=result
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f q) (subst_term f tick) (subst_term f L) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b) (subst_term f r).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,!up_parameters_subst,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma point_bounded O K J P Q m q tick k C n D E t B b r u V:bounded (point O K J P Q m q tick k C n D E t B b r u V).
Proof. unfold point;apply bounded_and;[apply ArithmeticFusedRetainedClosure.point_bounded|apply bounded_and;
 [apply ArithmeticFusedClosureClassifiers.all_bounded|apply ArithmeticFusedClosureIndex.live_bounded]]. Qed.
Lemma result_bounded O K J P Q m q tick L k C n D E t B b r:bounded (result O K J P Q m q tick L k C n D E t B b r).
Proof. apply exists_bounded,point_bounded. Qed.
Definition from_return G O K J P Q m q tick L k C n D E t B b r
 (R:derives G (ArithmeticFusedRetainedClosure.result O K J P Q m q L k C n D E t B b r))
 (CB:derives G (ArithmeticFusedClosureClassifiers.all O K m q k C n E))
 (LIVE:derives G (ArithmeticFusedClosureIndex.live q k tick)):
 derives G (result O K J P Q m q tick L k C n D E t B b r).
Proof.
 pose proof (push 2 L G _ CB) as PC;unfold raise in PC;rewrite ArithmeticFusedClosureClassifiers.all_ren in PC.
 pose proof (push 2 L G _ LIVE) as PL;unfold raise in PL;rewrite ArithmeticFusedClosureIndex.live_ren in PL.
 unfold result;eapply ArithmeticBoundedBlockMapping.map_block;[|exact R].
 apply and_intro;[apply here|apply and_intro;apply under;assumption].
Defined.
Definition environment G O K J P Q m q tick k C n D E t B b r u V
 (H:derives G (point O K J P Q m q tick k C n D E t B b r u V))
 (LAM:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):
 derives G (ArithmeticFusedClosureEnvironment.enveloped O P Q K m q k C n D E).
Proof.
 pose proof (imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ H))) LAM) as CL.
 apply and_intro;[eapply and_left;exact CL|eapply and_left;eapply and_right;exact H].
Defined.
Definition total G O P0 s v q k C Env t B b bv r
 (IN:derives G (ArithmeticFusedCapturedIndexReturn.inputs O P0 s v q k C Env t B b bv r))
 (CB:derives G (ArithmeticFusedClosureClassifiers.all O
 (ArithmeticWorkerConstructionSetup.source (ArithmeticFusedFutureFrameEntries.worker s)) (ArithmeticFusedFutureFrameEntries.bound s) q k C
 (ArithmeticFusedFutureFrameEntries.depth v) Env))
 (LIVE:derives G (ArithmeticFusedClosureIndex.live q k (ArithmeticFusedFutureFrameEntries.tick v))):
 derives G (result O (ArithmeticWorkerConstructionSetup.source (ArithmeticFusedFutureFrameEntries.worker s))
 (ArithmeticFusedFutureFrameEntries.interpretation s) P0 (ArithmeticFusedCapturedPrefix.target s v)
 (ArithmeticFusedFutureFrameEntries.bound s) q (ArithmeticFusedFutureFrameEntries.tick v) (ArithmeticFusedCapturedNumerics.width O s)
 k C (ArithmeticFusedFutureFrameEntries.depth v) (ArithmeticFusedFutureFrameEntries.context v) Env t B b r).
Proof. eapply from_return;[exact (ArithmeticFusedCapturedIndexReturn.total G O P0 s v q k C Env t B b bv r IN)|exact CB|exact LIVE]. Defined.
End ArithmeticFusedCapturedCapsule.
Print Assumptions ArithmeticFusedCapturedCapsule.environment.
Print Assumptions ArithmeticFusedCapturedCapsule.total.
