(** Bound both returned zero-rank codes from the five visible input fields.
    The sizes of the input typing, environment and output observers affect
    only a fresh comparison table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTypedReplacementSyntax ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticTypedModelSyntax ArithmeticTypingScopes ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticFusedZeroApplicationClosure ArithmeticUniformRawReplacement ArithmeticFusedZeroOutput ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice.
Module ArithmeticFusedZeroVisibleBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition cap O K N w:=let D:=Add (normal_bound O) (syntax_bound O) in ArithmeticFusedZeroSelection.sum
 [ArithmeticScopeCarrier.scope_limit D;ArithmeticNormalCallBounds.both_head D D;syntax_bound K;worker_bound K;
 syntax_bound N;worker_bound N;ArithmeticUniformRawReplacement.size w].
Lemma cap_ren O K N w f:rename_term f (cap O K N w)=cap (rename_parameters f O) (rename_parameters f K) (rename_parameters f N) (rename_term f w).
Proof. unfold cap;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticFusedZeroApplicationClosure.both_rename,ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Definition fields w n k E t A:=And (Le n w) (And (Le k w) (And (Le E w) (And (Le t w) (Le A w)))).
Definition observed O K N w n k C E t A u V:=And (conditions O) (And (conditions K) (And (conditions N)
 (And (typing O k C t A) (And (scoped K n k E) (And (replaced N Zero n E t u) (And (replaced N Zero n E A V) (fields w n k E t A))))))).
Lemma observed_ren O K N w n k C E t A u V f:rename_formula f (observed O K N w n k C E t A u V)=
 observed (rename_parameters f O) (rename_parameters f K) (rename_parameters f N) (rename_term f w) (rename_term f n) (rename_term f k)
 (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold observed,fields;cbn [rename_formula];rewrite !conditions_rename,typing_rename,scoped_rename,!replaced_rename;reflexivity. Qed.
Definition bound G T w n k E t v (M:derives G (conditions T)) (SC:derives G (scoped T n k E))
 (ST:derives G (fact (syntax_table T) (Succ (syntax_bound T)) Scope [k;t]))
 (PR:derives G (replaced T Zero n E t v)) (SW:derives G (Le (ArithmeticUniformRawReplacement.size w) (syntax_bound T)))
 (WW:derives G (Le (ArithmeticUniformRawReplacement.size w) (worker_bound T))) (BN:derives G (Le n w)) (BK:derives G (Le k w))
 (BE:derives G (Le E w)) (BT:derives G (Le t w)):derives G (Le v (ArithmeticUniformRawReplacement.size w)).
Proof. apply (ArithmeticFusedZeroOutput.bound G T w n k E t v);apply and_intro.
 - apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (worker_model _ _ M)|]].
   apply and_intro;[exact SC|apply and_intro;[exact ST|apply and_intro;[exact BN|apply and_intro;[exact BK|apply and_intro;assumption]]]].
 - apply and_intro;[exact PR|apply and_intro;assumption].
Defined.
Definition at_model G O K N w n k C E t A u V R H J I
 (M:derives G (ArithmeticTypedModelSyntax.point (cap O K N w) R H J I)) (Z:derives G (observed O K N w n k C E t A u V)):
 derives G (And (Le u (ArithmeticUniformRawReplacement.size w)) (Le V (ArithmeticUniformRawReplacement.size w))).
Proof.
 pose (T:=ArithmeticTypedModelSyntax.instance (cap O K N w) R H J I). pose proof (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ M) as MT.
 pose proof (and_left _ _ _ Z) as MO;eapply and_right in Z. pose proof (and_left _ _ _ Z) as MK;eapply and_right in Z.
 pose proof (and_left _ _ _ Z) as MN;eapply and_right in Z. pose proof (and_left _ _ _ Z) as TY;eapply and_right in Z.
 pose proof (and_left _ _ _ Z) as ES;eapply and_right in Z. pose proof (and_left _ _ _ Z) as RT;eapply and_right in Z.
 pose proof (and_left _ _ _ Z) as RA;eapply and_right in Z.
 assert (B:derives G (Le (cap O K N w) (syntax_bound T))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert (ZB:derives G (Le (cap O K N w) (normal_bound T))) by apply ArithmeticTypedModelSyntax.normal_cover.
 pose proof (ArithmeticTypingScopes.typing_scopes G (normal_bound O) (syntax_bound O) (syntax_bound T) (normal_bound T) (syntax_table O) (syntax_table T)
 (normal_table O) (normal_table T) k C t A ltac:(eapply transitive;[|exact B];unfold cap;ArithmeticFusedZeroSelection.pick)
 ltac:(eapply transitive;[|exact ZB];unfold cap;ArithmeticFusedZeroSelection.pick) (original_model _ _ MO) (original_model _ _ MT)
 (normal_model _ _ MO) (normal_model _ _ MT) TY) as S.
 assert (KS:derives G (Le (syntax_bound K) (syntax_bound T))) by (eapply transitive;[|exact B];unfold cap;ArithmeticFusedZeroSelection.pick).
 assert (KW:derives G (Le (worker_bound K) (cap O K N w))) by (unfold cap;ArithmeticFusedZeroSelection.pick).
 assert (NS:derives G (Le (syntax_bound N) (syntax_bound T))) by (eapply transitive;[|exact B];unfold cap;ArithmeticFusedZeroSelection.pick).
 assert (NW:derives G (Le (worker_bound N) (cap O K N w))) by (unfold cap;ArithmeticFusedZeroSelection.pick).
 assert (AW:derives G (Le (ArithmeticUniformRawReplacement.size w) (cap O K N w))) by (unfold cap;ArithmeticFusedZeroSelection.pick).
 pose proof (ArithmeticTypedDestinationCarriers.worker G K T ArithmeticHereditaryProgram.EnvScope [n;k;E] MK MT KS KW ES) as EW.
 pose proof (and_left _ _ _ Z) as BN;eapply and_right in Z. pose proof (and_left _ _ _ Z) as BK;eapply and_right in Z.
 pose proof (and_left _ _ _ Z) as BE;eapply and_right in Z.
 apply and_intro.
 - apply (bound G T w n k E t u MT EW (and_left _ _ _ (and_right _ _ _ S))
 (ArithmeticTypedDestinationCarriers.worker G N T ArithmeticHereditaryProgram.Replace [Zero;n;E;t;u] MN MT NS NW RT)
 (transitive _ _ _ _ AW B) AW BN BK BE (and_left _ _ _ Z)).
 - apply (bound G T w n k E A V MT EW (and_right _ _ _ (and_right _ _ _ S))
 (ArithmeticTypedDestinationCarriers.worker G N T ArithmeticHereditaryProgram.Replace [Zero;n;E;A;V] MN MT NS NW RA)
 (transitive _ _ _ _ AW B) AW BN BK BE (and_right _ _ _ Z)).
Defined.
Definition both G O K N w n k C E t A u V (Z:derives G (observed O K N w n k C E t A u V)):
 derives G (And (Le u (ArithmeticUniformRawReplacement.size w)) (Le V (ArithmeticUniformRawReplacement.size w))).
Proof. eapply (ArithmeticFusedZeroModelChoice.typed G (cap O K N w));intros J f mv R H W I T _.
 rewrite cap_ren in T;cbn [rename_formula];rewrite ArithmeticUniformRawReplacement.size_rename.
 pose proof (mv _ Z) as P;rewrite observed_ren in P;eapply at_model;[exact T|exact P]. Defined.
Definition inputs O K N w n k C E t A:=And (conditions O) (And (conditions K) (And (conditions N)
 (And (typing O k C t A) (And (scoped K n k E) (fields w n k E t A))))).
Lemma inputs_ren O K N w n k C E t A f:rename_formula f (inputs O K N w n k C E t A)=
 inputs (rename_parameters f O) (rename_parameters f K) (rename_parameters f N) (rename_term f w) (rename_term f n) (rename_term f k)
 (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f A).
Proof. unfold inputs,fields;cbn [rename_formula];rewrite !conditions_rename,typing_rename,scoped_rename;reflexivity. Qed.
Definition take G O K N w n k C D E t A u V (M:derives G (inputs O K N w n k C E t A))
 (Q:derives G (ArithmeticTypedReplacementSyntax.point N N (worker_bound N) (worker_table N) Zero k C n D E t A u V)):
 derives G (ArithmeticTypedReplacementSyntax.result N N (ArithmeticUniformRawReplacement.size w) (worker_bound N) (worker_table N) Zero k C n D E t A).
Proof.
 assert (P:derives G (observed O K N w n k C E t A u V)).
 { do 5 (apply and_intro;[eapply and_left;exact M|eapply and_right in M]).
   apply and_intro;[eapply and_left;exact Q|apply and_intro;[eapply and_left;eapply and_right;exact Q|exact M]]. }
 pose proof (both _ _ _ _ _ _ _ _ _ _ _ _ _ P) as B.
 eapply (ArithmeticTypedReplacementSyntax.introduce _ _ _ _ _ _ _ _ _ _ _ _ _ _ u V);
 [eapply and_left;exact B|eapply and_right;exact B|eapply and_left;exact Q|eapply and_left;eapply and_right;exact Q|
 eapply and_left;do 2 eapply and_right;exact Q|eapply and_left;do 3 eapply and_right;exact Q|do 4 eapply and_right;exact Q].
Defined.
Definition shrink G O K N B w n k C D E t A (M:derives G (inputs O K N w n k C E t A))
 (Z:derives G (ArithmeticTypedReplacementSyntax.result N N B (worker_bound N) (worker_table N) Zero k C n D E t A)):
 derives G (ArithmeticTypedReplacementSyntax.result N N (ArithmeticUniformRawReplacement.size w) (worker_bound N) (worker_table N) Zero k C n D E t A).
Proof.
 pose proof (push 2 B G _ M) as P;unfold raise in P;rewrite inputs_ren in P.
 eapply (eliminate 2 B);[|exact Z];unfold raise;rewrite ArithmeticTypedReplacementSyntax.result_rename,ArithmeticUniformRawReplacement.size_rename.
 apply (take _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 N) _ _ _ _ _ _ _ _ (Var 1) (Var 0));[apply under;exact P|apply here].
Defined.
End ArithmeticFusedZeroVisibleBudget.
Print Assumptions ArithmeticFusedZeroVisibleBudget.both.
Print Assumptions ArithmeticFusedZeroVisibleBudget.shrink.
