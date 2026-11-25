(** Populate all future entries from the ordinary starting substitution.
    Scopedness of the same code is recovered in the independent offset
    observer, and each original entry gives the typing at all prefixes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticJointEnvironment
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticFusedFutureTyping ArithmeticFusedFutureWorldEnvironment.
Module ArithmeticFusedFutureInitialization.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Module L:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation env0 P T:=(J.environment (source P) (K P) T (width P) one (arity P) (domain P) (depth P) (context P) (env P)).
Local Abbreviation ctx P:=(ArithmeticCheckerFacts.fact (syntax_table (source P)) (Succ (syntax_bound (source P))) Context [arity P;domain P]).
Local Abbreviation orig P T i A u V:=(J.value (source P) (K P) T one (arity P) (domain P) (depth P) (context P) (env P) i A u V).
Local Abbreviation look P i A:=(lookup (source P) (domain P) i A).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition ready P T:=And (models P) (And (conditions T) (And (Le (syntax_bound T) (Q.src_bound (prefixes P))) (Le (normal_bound T) (Q.src_bound (prefixes P))))).
Lemma ready_ren P T f:rename_formula f (ready P T)=ready (ren f P) (rename_parameters f T).
Proof. unfold ready;cbn [rename_formula];rewrite models_ren,conditions_rename;reflexivity. Qed.
Definition accept G P T i A u V (M:derives G (ready P T)) (H:derives G (orig P T i A u V)):derives G (value P i A u V).
Proof. pose proof (and_left _ _ _ M) as R. assert (I:derives G (ArithmeticFusedFutureTyping.interpretation (prefixes P) (target P))) by (field R).
 assert (MP:derives G (ArithmeticTypingOffsetSetup.conditions (prefixes P))) by (field I). assert (T0:derives G (conditions T)) by (field M).
 assert (O:derives G (ArithmeticTypingOffsetOrigin.origin (prefixes P) (depth P) (context P) u V)).
 { eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound T) (Q.src_bound (prefixes P)) (syntax_bound T) (Q.src_bound (prefixes P)) (syntax_table T) (Q.src_original (prefixes P)) (normal_table T) (Q.src_aux (prefixes P)) ArithmeticNormalizedProgram.Typing [depth P;context P;u;V]);[field M|field M|
 exact (original_model _ _ T0)|exact (ArithmeticTypingOffsetSetup.source_original _ _ MP)|exact (normal_model _ _ T0)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ MP)|field H]. }
 pose proof (ArithmeticFusedFutureTyping.initial _ _ _ _ _ _ _ I O) as F.
 unfold value;do 5 (apply and_intro;[first [field H|field F]|]);field F.
Defined.
Definition witness_at G P T i A (M:derives G (ready P T))
 (H:derives G (J.witness (source P) (K P) T (width P) one (arity P) (domain P) (depth P) (context P) (env P) i A)):derives G (witness P i A).
Proof. pose proof (push 2 (width P) G _ M) as PM;unfold raise in PM;rewrite ready_ren in PM.
 unfold witness,J.witness in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 eapply (accept _ (lift 2 P) (up_parameters 2 T));[apply under;exact PM|apply here].
Defined.
Definition all_entries G P T (M:derives G (ready P T)) (E:derives G (env0 P T)):derives G (entries P).
Proof. pose (b:=syntax_bound (source P));pose proof (push 2 b G _ M) as PM;unfold raise in PM;rewrite ready_ren in PM.
 pose proof (push 2 b G _ E) as PE;unfold raise in PE;rewrite J.environment_rename in PE.
 apply introduce,imp_intro,imp_intro;eapply (witness_at _ (lift 2 P) (up_parameters 2 T));[apply under,under;exact PM|].
 eapply J.use;[apply under,under;exact PE|apply under,here|apply here].
Defined.
Definition numbers P:=And (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (L.source_bound (maps P))) (L.base_bound (maps P)))
 (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [depth P;arity P;env P]) (L.source_bound (maps P))).
Definition start G P T (M:derives G (ready P T)) (R:derives G (numbers P)) (C:derives G (ctx P)) (E:derives G (env0 P T)):derives G (And (initial P) (entries P)).
Proof. pose proof (and_left _ _ _ M) as F;pose proof (and_left _ _ _ F) as J0.
 assert (MC:derives G (ArithmeticWorkerConstructionSetup.conditions (construction P))) by (field J0).
 assert (LM:derives G (L.conditions (maps P))) by (field J0). pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MC) as K0.
 apply and_intro;[apply and_intro;[exact F|apply and_intro;[exact C|apply and_intro;[|field E]]]|exact (all_entries G P T M E)].
 eapply (ArithmeticPolynomialEnvironmentScopeRecovery.recover _ (syntax_bound (K P)) (syntax_table (K P)) (worker_bound (K P)) (worker_table (K P)) (L.base_bound (maps P)) (L.base_table (maps P)) (L.source_bound (maps P)) (L.source_table (maps P)));
 [exact (original_model _ _ K0)|exact (worker_model _ _ K0)|exact (L.base_model _ _ LM)|exact (L.source_model _ _ LM)|field R|field E|field R].
Defined.
End ArithmeticFusedFutureInitialization.
Print Assumptions ArithmeticFusedFutureInitialization.start.
