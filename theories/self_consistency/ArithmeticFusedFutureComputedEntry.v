(** Construct the hereditary proper child's output with typing at every
    future target prefix. Its two output scopes and all intermediate calls
    come from genuine compact operations. No target Wf in an earlier
    auxiliary model is needed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalCallBounds ArithmeticScopeCarrier ArithmeticTypingScopes ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticTypedReplacementSyntax ArithmeticJointEnvironment ArithmeticWorkerSourceScope ArithmeticWorkerConstructionSetup
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentBridge ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticFusedWorkerRow ArithmeticFusedRankOneReplaySyntax ArithmeticFusedRankOneReentry ArithmeticFusedFutureRankOne ArithmeticFusedFutureTyping ArithmeticFusedFutureNaturality ArithmeticFusedFutureSibling ArithmeticFusedFutureInduction
 ArithmeticFusedFutureOperationalHistory ArithmeticFusedFutureProperChild ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureNestedSibling.
Module ArithmeticFusedFutureComputedEntry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Local Abbreviation Q P:=(ArithmeticTypingOffsetParameters.substitutions (prefixes P)).
Local Abbreviation h P:=(ArithmeticTypingOffsetParameters.amount (prefixes P)).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation small P t v:=(replaced (K P) one (depth P) (env P) t v).
Local Abbreviation large P t v:=(replaced (target P) one (depth P) (env P) t v).
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation scope J k t:=(ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) Scope [k;t]).
Local Abbreviation normalenv:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation st:=ArithmeticFusedFutureNestedSibling.start.
Local Abbreviation avail:=ArithmeticFusedFutureOperationalHistory.available.
Local Abbreviation cover:=ArithmeticFusedFutureOperationalHistory.cover.
Local Abbreviation future:=ArithmeticFusedFutureTyping.all_prefixes.
Local Abbreviation output P t A u V:=(ArithmeticTypedReplacementSyntax.point (source P) (target P) (worker_bound (target P)) (worker_table (target P)) one (arity P) (domain P) (depth P) (context P) (env P) t A u V).
Local Abbreviation prior:=ArithmeticFusedFutureProperChild.prior.
Local Abbreviation nr:=ArithmeticHereditaryNaturalitySetup.rename_parameters.
Local Abbreviation nu:=ArithmeticHereditaryNaturalitySetup.up_parameters.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition allocation P N:=And (ArithmeticFusedFutureNaturality.aligned N (maps P) (prefixes P))
 (Le (ArithmeticWorkerConstructionSetup.scope_bound (construction P)) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))).
Definition anchored P t v:=And (small P t v) (sc (prefixes P) (depth P) v).
Definition joined P t A u V:=And (output P t A u V) (And (anchored P t u) (And (anchored P A V) (future (prefixes P) (target P) (depth P) (context P) u V))).
Definition result P B t A:=exists_block 2 B (joined (lift 2 P) (up 2 t) (up 2 A) (Var 1) (Var 0)).
Lemma allocation_ren P N f:rename_formula f (allocation P N)=allocation (ren f P) (nr f N).
Proof. unfold allocation;cbn [rename_formula];rewrite ArithmeticFusedFutureInduction.models_ren;reflexivity. Qed.
Lemma anchored_ren P t v f:rename_formula f (anchored P t v)=anchored (ren f P) (rename_term f t) (rename_term f v).
Proof. unfold anchored;cbn [rename_formula];rewrite replaced_rename,ArithmeticTypingOffsetOrigin.type_scope_rename;reflexivity. Qed.
Lemma joined_ren P t A u V f:rename_formula f (joined P t A u V)=joined (ren f P) (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold joined;cbn [rename_formula];rewrite ArithmeticTypedReplacementSyntax.point_rename,!anchored_ren,ArithmeticFusedFutureTyping.all_ren;reflexivity. Qed.
Definition resources P N B t A:=And (initial P) (And (ArithmeticFusedFutureRankOne.fixed N (maps P) (prefixes P) (source P) (K P) (target P) (ceiling P) B (arity P) (depth P) t A)
 (typing (source P) (arity P) (domain P) t A)).
Lemma resources_ren P N B t A f:rename_formula f (resources P N B t A)=resources (ren f P) (nr f N) (rename_term f B) (rename_term f t) (rename_term f A).
Proof. unfold resources;cbn [rename_formula];rewrite initial_ren,ArithmeticFusedFutureNestedSibling.fixed_ren,typing_rename;reflexivity. Qed.
Definition source_resources G P N I B t A parent (H:derives G (st P N I B t A parent)):derives G (resources P N B t A).
Proof. unfold resources;apply and_intro;[getH H|apply and_intro;getH H]. Defined.
Definition recover_base G P N B s A t v (H:derives G (resources P N B s A)) (M:derives G (allocation P N))
 (ES:derives G (scoped (target P) (depth P) (arity P) (env P))) (BT:derives G (Le t (ceiling P))) (ST:derives G (scope (target P) (arity P) t))
 (R:derives G (large P t v)):derives G (anchored P t v).
Proof. pose proof (and_left _ _ _ H) as E. pose proof (and_left _ _ _ E) as D. pose proof (and_left _ _ _ D) as C.
 assert (CM:derives G (ArithmeticWorkerConstructionSetup.conditions (construction P))) by (getH C).
 assert (LM:derives G (ArithmeticOffsetEnvironmentSetup.conditions (maps P))) by (getH C).
 assert (JR:derives G (ArithmeticFusedRankOneReplaySyntax.room (target P) (K P) (ceiling P))) by (getH C).
 assert (IN:derives G (ArithmeticFusedFutureTyping.interpretation (prefixes P) (target P))) by (getH D).
 assert (J:derives G (conditions (target P))) by (getH JR). assert (MK:derives G (conditions (K P))) by (getH JR).
 assert (BN:derives G (Le (depth P) (ceiling P))) by (eapply transitive with (t:=Add (depth P) (h P));[apply ArithmeticAdditionCancellation.extend_right|getH D]).
 pose proof (ArithmeticOffsetEnvironmentBridge.zero_fact _ (maps P) (depth P) (arity P) (env P) LM ltac:(getH E)) as Z.
 assert (BE:derives G (Le (env P) (ceiling P))) by (eapply transitive;[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ Zero (env P) (env P) 2 Z)|getH D]).
 assert (NE:derives G (normalenv (target P) (depth P) (env P))) by (eapply ArithmeticTypedDestinationCarriers.normal_environment;[exact MK|exact J|getH JR|getH C|getH C|getH E]).
 pose proof (ArithmeticFusedRankOneReentry.recover _ (target P) (K P) (ceiling P) (depth P) (arity P) (env P) t v JR BN ltac:(getH D) BE BT ES NE ST R) as SR.
 apply and_intro;[exact SR|].
 eapply ArithmeticModelCarrier.original_fact;[getH M|exact (ArithmeticWorkerConstructionSetup.scope_model _ _ CM)|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ (prefixes P) ltac:(getH IN)))|].
 exact (ArithmeticWorkerSourceScope.replacement _ (K P) _ _ one (depth P) (env P) t v MK (ArithmeticWorkerConstructionSetup.scope_model _ _ CM) (ArithmeticWorkerConstructionSetup.source_scope_include _ _ CM) (ArithmeticWorkerConstructionSetup.source_scope_cover _ _ CM) SR ltac:(getH E)).
Defined.
Definition recover G P N I B s A parent t v (H:derives G (st P N I B s A parent)) (M:derives G (allocation P N))
 (ES:derives G (scoped (target P) (depth P) (arity P) (env P))) (BT:derives G (Le t (ceiling P))) (ST:derives G (scope (target P) (arity P) t))
 (R:derives G (large P t v)):derives G (anchored P t v).
Proof. exact (recover_base G P N B s A t v (source_resources _ P N I B s A parent H) M ES BT ST R). Defined.
Definition inputs_base G P N B s A (H:derives G (resources P N B s A)):
 derives G (And (scope (target P) (arity P) s) (scope (target P) (arity P) A)).
Proof. pose proof (and_left _ _ _ H) as E;pose proof (and_left _ _ _ E) as D.
 assert (F:derives G (ArithmeticFusedFutureRankOne.fixed N (maps P) (prefixes P) (source P) (K P) (target P) (ceiling P) B (arity P) (depth P) s A)) by (getH H).
 assert (O:derives G (conditions (source P))) by (getH D). assert (IN:derives G (ArithmeticFusedFutureTyping.interpretation (prefixes P) (target P))) by (getH D).
 assert (J:derives G (conditions (target P))) by (getH IN).
 eapply and_right;exact (ArithmeticTypingScopes.typing_scopes _ (normal_bound (source P)) (syntax_bound (source P)) (syntax_bound (target P)) (normal_bound (target P)) (syntax_table (source P)) (syntax_table (target P)) (normal_table (source P)) (normal_table (target P)) (arity P) (domain P) s A
 ltac:(getH F) ltac:(getH F) (original_model _ _ O) (original_model _ _ J) (normal_model _ _ O) (normal_model _ _ J) ltac:(getH H)).
Defined.
Definition inputs G P N I B s A parent (H:derives G (st P N I B s A parent)):
 derives G (And (scope (target P) (arity P) s) (scope (target P) (arity P) A)).
Proof. exact (inputs_base G P N B s A (source_resources _ P N I B s A parent H)). Defined.
Definition history_base G P N B s A t v (H:derives G (resources P N B s A)) (M:derives G (allocation P N))
 (BT:derives G (Le t (ceiling P))) (ST:derives G (scope (target P) (arity P) t)) (C:derives G (anchored P t v)):
 derives G (ArithmeticFusedFutureSibling.basis N (maps P) (prefixes P) one (depth P) (env P) t v).
Proof. pose proof (and_left _ _ _ H) as E;pose proof (and_left _ _ _ E) as D.
 assert (F:derives G (ArithmeticFusedFutureRankOne.fixed N (maps P) (prefixes P) (source P) (K P) (target P) (ceiling P) B (arity P) (depth P) s A)) by (getH H).
 assert (covers:derives G (cover P N)) by (apply and_intro;[getH F|apply and_intro;getH F]).
 assert (U:derives G (ArithmeticFusedFutureOperationalHistory.start P t v)) by (apply and_intro;[exact E|apply and_intro;[exact BT|apply and_intro;[exact ST|getH C]]]).
 unfold ArithmeticFusedFutureSibling.basis;apply and_intro;[|exact (avail _ P N t v U covers)].
 unfold ArithmeticFusedFutureInduction.start;apply and_intro;[getH M|apply and_intro;[getH C|apply and_intro;[|getH D]]].
 eapply (ArithmeticFusedFutureOperationalHistory.export_call _ P N);[exact E|exact covers|getH C].
Defined.
Definition history G P N I B s A parent t v (H:derives G (st P N I B s A parent)) (M:derives G (allocation P N))
 (BT:derives G (Le t (ceiling P))) (ST:derives G (scope (target P) (arity P) t)) (C:derives G (anchored P t v)):
 derives G (ArithmeticFusedFutureSibling.basis N (maps P) (prefixes P) one (depth P) (env P) t v).
Proof. exact (history_base G P N B s A t v (source_resources _ P N I B s A parent H) M BT ST C). Defined.
Definition from_worlds G P N B t A u V (H:derives G (resources P N B t A)) (M:derives G (allocation P N))
 (ES:derives G (scoped (target P) (depth P) (arity P) (env P))) (R:derives G (output P t A u V)) (W:derives G (ArithmeticFusedFutureNestedSibling.result P N B t A)):derives G (joined P t A u V).
Proof. pose proof (inputs_base _ P N B t A H) as S.
 assert (F:derives G (ArithmeticFusedFutureRankOne.fixed N (maps P) (prefixes P) (source P) (K P) (target P) (ceiling P) B (arity P) (depth P) t A)) by (getH H).
 pose proof (recover_base _ P N B t A t u H M ES ltac:(getH F) (and_left _ _ _ S) ltac:(getH R)) as U.
 pose proof (recover_base _ P N B t A A V H M ES ltac:(getH F) (and_right _ _ _ S) ltac:(getH R)) as Y.
 apply and_intro;[exact R|apply and_intro;[exact U|apply and_intro;[exact Y|]]].
 eapply (ArithmeticFusedFutureSibling.promise _ N (maps P) (prefixes P) (source P) (target P) B one (arity P) (domain P) (depth P) (context P) (env P) t A u V);
 [exact (history_base _ P N B t A t u H M ltac:(getH F) (and_left _ _ _ S) U)|exact (history_base _ P N B t A A V H M ltac:(getH F) (and_right _ _ _ S) Y)|exact W].
Defined.
Definition from_output G P N I B t A parent u V (H:derives G (st P N I B t A parent)) (M:derives G (allocation P N))
 (ES:derives G (scoped (target P) (depth P) (arity P) (env P))) (R:derives G (output P t A u V)):derives G (joined P t A u V).
Proof. exact (from_worlds G P N B t A u V (source_resources _ P N I B t A parent H) M ES R (ArithmeticFusedFutureNestedSibling.worlds _ P N I B t A parent H)). Defined.
Definition enriched G P N I B t A parent (H:derives G (st P N I B t A parent)) (M:derives G (allocation P N))
 (ES:derives G (scoped (target P) (depth P) (arity P) (env P)))
 (R:derives G (ArithmeticTypedReplacementSyntax.result (source P) (target P) B (worker_bound (target P)) (worker_table (target P)) one (arity P) (domain P) (depth P) (context P) (env P) t A)):
 derives G (result P B t A).
Proof. pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite ArithmeticFusedFutureNestedSibling.start_ren in PH.
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite allocation_ren in PM.
 pose proof (push 2 B G _ ES) as PE;unfold raise in PE;rewrite scoped_rename in PE.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact R]. eapply (from_output _ (lift 2 P) (nu 2 N) (up 2 I) (up 2 B) (up 2 t) (up 2 A) (up 2 parent) (Var 1) (Var 0));
 [apply under;exact PH|apply under;exact PM|apply under;exact PE|apply here].
Defined.
Definition proper G P N I B t A L parent (H:derives G (st P N I B t A parent)) (M:derives G (allocation P N))
 (D:derives G (ArithmeticFusedWorkerRow.data I t A L)) (R:derives G (ArithmeticFusedWorkerRow.room (target P) B one (depth P) (context P) (env P) t A))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (target P) (depth P) (context P)))
 (E:derives G (ArithmeticJointEnvironment.environment (source P) (target P) (target P) L one (arity P) (domain P) (depth P) (context P) (env P))):
 derives G (result P B t A).
Proof. eapply (enriched _ P N I B t A parent H M);[getH E|].
 eapply (ArithmeticFusedFutureProperChild.result_at _ (source P) (target P) I B one (arity P) (domain P) (depth P) (context P) (env P) t A L parent);
 [getH H|getH H|exact D|exact R|getH H|getH H|exact WF|exact E].
Defined.
End ArithmeticFusedFutureComputedEntry.
Print Assumptions ArithmeticFusedFutureComputedEntry.from_worlds.
Print Assumptions ArithmeticFusedFutureComputedEntry.from_output.
Print Assumptions ArithmeticFusedFutureComputedEntry.proper.
