(** Compute an actual proper-child result at arbitrary future prefixes.
    The original same-rank structural hypothesis is used strictly below the
    parent. Future joint environments are assembled from their original
    substitution entries. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticOffsetSubstitutionSetup
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticWorkerConstructionSetup ArithmeticFusedRankOneReplaySyntax
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentTotality ArithmeticOffsetEnvironmentBridge ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticFixedOriginInterpretation ArithmeticFusedWorkerRow ArithmeticFusedFutureTyping ArithmeticFusedFutureSibling ArithmeticFusedFutureContexts ArithmeticFusedFuturePopulation ArithmeticFusedFutureInduction
 ArithmeticFusedFutureRankOne ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureProperChild.
Module ArithmeticFusedFutureNestedSibling.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation small P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Local Abbreviation cap P:=(ArithmeticOffsetSubstitutionSetup.offset_bound (ArithmeticTypingOffsetParameters.substitutions (prefixes P))).
Local Abbreviation h P:=(ArithmeticTypingOffsetParameters.amount (prefixes P)).
Local Abbreviation fixed:=ArithmeticFusedFutureRankOne.fixed.
Local Abbreviation prior:=ArithmeticFusedFutureProperChild.prior.
Local Abbreviation data:=ArithmeticFusedWorkerRow.data.
Local Abbreviation fw:=ArithmeticFusedFutureSibling.worlds.
Local Abbreviation packet:=ArithmeticFusedFutureSibling.packet.
Local Abbreviation observed:=ArithmeticFusedFutureSibling.world.
Local Abbreviation world P d X:=(observed (prefixes P) (depth P) (context P) d X).
Local Abbreviation map_at P d F:=(ArithmeticOffsetEnvironmentBridge.output (maps P) d (depth P) (arity P) (env P) F).
Local Abbreviation nr:=ArithmeticHereditaryNaturalitySetup.rename_parameters.
Local Abbreviation nu:=ArithmeticHereditaryNaturalitySetup.up_parameters.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition start P K I B t A parent:=And (initial P) (And (entries P)
 (And (fixed K (maps P) (prefixes P) (source P) (small P) (target P) (ceiling P) B (arity P) (depth P) t A)
 (And (typing (source P) (arity P) (domain P) t A) (And (ArithmeticHereditaryNormalSyntax.normal (source P) (arity P) t)
 (And (data I t A (cap P)) (And (Le (Succ t) parent) (prior (source P) (target P) I B one parent))))))).
Definition result P K B t A:=fw K (maps P) (prefixes P) (source P) (target P) B one (arity P) (domain P) (depth P) (context P) (env P) t A.
Definition point P K B t A d X:=packet K (maps P) (source P) (target P) B one (arity P) (domain P) (depth P) (env P) t A d X.
Lemma fixed_ren K L Q O W J m B k n t A g:rename_formula g (fixed K L Q O W J m B k n t A)=fixed (nr g K) (ArithmeticOffsetEnvironmentSetup.rename_parameters g L)
 (ArithmeticTypingOffsetParameters.rename_parameters g Q) (rename_parameters g O) (rename_parameters g W) (rename_parameters g J)
 (rename_term g m) (rename_term g B) (rename_term g k) (rename_term g n) (rename_term g t) (rename_term g A).
Proof. unfold fixed,ArithmeticFusedFutureTyping.interpretation,ArithmeticHereditaryProgram.query,ArithmeticNormalizedProgram.query;cbn [rename_formula rename_term];
 rewrite ArithmeticHereditaryNaturalitySetup.conditions_rename,ArithmeticFusedRankOneReplaySyntax.room_ren,ArithmeticTypingOffsetSetup.conditions_rename,!conditions_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma start_ren P K I B t A parent g:rename_formula g (start P K I B t A parent)=start (ren g P) (nr g K) (rename_term g I) (rename_term g B) (rename_term g t) (rename_term g A) (rename_term g parent).
Proof. unfold start,data;cbn [rename_formula];rewrite initial_ren,entries_ren,fixed_ren,typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticFusedFutureProperChild.prior_ren;reflexivity. Qed.
Lemma point_ren P K B t A d X g:rename_formula g (point P K B t A d X)=point (ren g P) (nr g K) (rename_term g B) (rename_term g t) (rename_term g A) (rename_term g d) (rename_term g X).
Proof. unfold point;rewrite ArithmeticFusedFutureSibling.packet_ren;reflexivity. Qed.
Definition from_map G P K I B t A parent d X F (H:derives G (start P K I B t A parent)) (W:derives G (world P d X)) (E:derives G (map_at P d F)):derives G (point P K B t A d X).
Proof. pose proof (ArithmeticFusedFutureWorldEnvironment.at_world G P d X F ltac:(getH H) W E ltac:(getH H)) as J.
 eapply (ArithmeticFusedFutureRankOne.actual G K (maps P) (prefixes P) (source P) (small P) (target P) (ceiling P) B I (cap P) (arity P) (domain P) (depth P) (context P) (env P) t A d X F);
 [getH H|getH H|getH H|exact W|getH E|exact J|getH H|].
 eapply (ArithmeticFusedFutureProperChild.select G (source P) (target P) I B one (arity P) (domain P) (Add (depth P) d) X F t A (cap P) parent);getH H.
Defined.
Definition at_prefix G P K I B t A parent d X (H:derives G (start P K I B t A parent)) (W:derives G (world P d X)):derives G (point P K B t A d X).
Proof. pose proof (and_left _ _ _ H) as M. pose proof (and_left _ _ _ M) as R. pose proof (and_left _ _ _ R) as C.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite start_ren in PH. pose proof (renaming _ _ Datatypes.S W) as PW;rewrite ArithmeticFusedFutureSibling.world_ren in PW.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G (maps P) d (depth P) (arity P) (env P) ltac:(getH C)
 (transitive G d (h P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)) ltac:(getH W) ltac:(getH R)) ltac:(getH M))|].
 unfold shift_formula;rewrite point_ren;eapply (from_map _ (ren Datatypes.S P) (nr Datatypes.S K) (shift_term I) (shift_term B) (shift_term t) (shift_term A) (shift_term parent) (shift_term d) (shift_term X) (Var 0));[apply under;exact PH|apply under;exact PW|eapply and_right;apply here].
Defined.
Definition worlds G P K I B t A parent (H:derives G (start P K I B t A parent)):derives G (result P K B t A).
Proof. pose (b:=ArithmeticFusedFutureTyping.box (prefixes P)). pose proof (push 2 b G _ H) as PH;unfold raise in PH;rewrite start_ren in PH.
 apply introduce,imp_intro;eapply (at_prefix _ (lift 2 P) (nu 2 K) (up 2 I) (up 2 B) (up 2 t) (up 2 A) (up 2 parent) (Var 1) (Var 0));[apply under;exact PH|apply here]. Defined.
Definition computed G P K I B t A parent v Y (H:derives G (start P K I B t A parent))
 (S:derives G (ArithmeticFusedFutureInduction.start K (maps P) (prefixes P) (h P) one (depth P) (env P) t v))
 (T:derives G (ArithmeticFusedFutureInduction.start K (maps P) (prefixes P) (h P) one (depth P) (env P) A Y))
 (C:derives G (ArithmeticFusedFutureContexts.finances (prefixes P) (depth P) (context P))):
 derives G (ArithmeticFusedFutureTyping.all_prefixes (prefixes P) (target P) (depth P) (context P) v Y).
Proof. eapply (ArithmeticFusedFuturePopulation.from_children _ K (maps P) (prefixes P) (source P) (target P) B one (arity P) (domain P) (depth P) (context P) (env P) t A v Y);
 [exact S|exact T|exact (worlds _ P K I B t A parent H)|exact (ArithmeticFusedFutureContexts.populate _ _ _ _ C)]. Defined.
End ArithmeticFusedFutureNestedSibling.
Print Assumptions ArithmeticFusedFutureNestedSibling.worlds.
Print Assumptions ArithmeticFusedFutureNestedSibling.computed.
