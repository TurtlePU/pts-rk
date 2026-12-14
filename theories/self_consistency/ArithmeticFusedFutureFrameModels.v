(** The actual fixed prefix, worker and offset maps satisfy the supported
    subject induction requirements simultaneously, including its leaf price.
    The starting environment may have been computed in a separate worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDomainSyntax ArithmeticEquality ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup
 ArithmeticHereditaryProgram ArithmeticTypedModelSyntax ArithmeticUniformRawReplacement ArithmeticFusedEnvironmentWidth ArithmeticJointEnvironment ArithmeticFusedTerminalEnvironment
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroSelection ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureTyping ArithmeticFusedFutureRankOne ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureNaturality
 ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureInitialization ArithmeticFusedWorkerLeaves ArithmeticFusedFutureZeroImage.
Module ArithmeticFusedFutureFrameModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module L:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Module M:=ArithmeticFusedFutureMapChoice.ArithmeticFusedFutureMapChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module A:=ArithmeticFusedFutureInitialization.ArithmeticFusedFutureInitialization.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module S:=ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation amt:=Q.amount.
Local Abbreviation cap:=ArithmeticFusedEnvironmentWidth.limit.
Local Abbreviation src:=C.source.
Local Abbreviation tr:=C.transport.
Local Abbreviation ctx O k A:=(ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;A]).
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation one:=(Succ Zero).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition start O K T w k D n X E z:=And (conditions O) (And (conditions K) (And (conditions T) (And (ctx O k D)
 (And (env O K T z one k D n X E) (And (Le k w) (And (Le n w) (And (Le E w) (And (Le (syntax_bound O) w)
 (And (Le (syntax_bound K) w) (And (Le (worker_bound K) w) (And (Le (normal_bound K) w) (And (Le (entry_bound K) w)
 (And (Le (syntax_bound T) w) (Le (normal_bound T) w)))))))))))))).
Definition instance O W L0 P J w h k D n X E z:=F.Parameters W L0 P O J (M.visible w h) z k D n X E.
Definition ready P w h B:=And (F.initial P) (And (F.entries P) (And (ArithmeticFusedFutureComputedEntry.allocation P (tr (F.construction P)))
 (And (ArithmeticFusedWorkerLeaves.setup (F.source P) (F.target P) B B)
 (And (ArithmeticFusedFutureZeroImage.shared (F.prefixes P) (F.target P))
 (And (Y.funded (F.maps P) (F.construction P) w h) (V.chosen (F.source P) (F.construction P) (F.prefixes P) (F.target P) w (F.ceiling P) B h)))))).
Lemma start_ren O K T w k D n X E z f:rename_formula f (start O K T w k D n X E z)=start (rename_parameters f O) (rename_parameters f K) (rename_parameters f T)
 (rn f w) (rn f k) (rn f D) (rn f n) (rn f X) (rn f E) (rn f z).
Proof. unfold start;cbn [rename_formula];rewrite !conditions_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticJointEnvironment.environment_rename;reflexivity. Qed.
Definition bounds G O K T W L0 P J w h k D n X E z B (h0:amt P=h) (m:=M.visible w h) (F0:=instance O W L0 P J w h k D n X E z)
 (H:derives G (start O K T w k D n X E z)) (fund:derives G (Y.funded L0 W w h))
 (chosen:derives G (V.chosen O W P J w m B h)):derives G (ready F0 w h B).
Proof.
 assert (MF:derives G (M.ready L0 w h)) by (field fund).
 assert (CM:derives G (C.conditions W)) by (field fund).
 pose proof (C.source_conditions _ _ CM) as KM.
 assert (RC:derives G (Y.capacities L0 (src W) w h)) by (field fund).
 assert (IN:derives G (ArithmeticFusedFutureTyping.interpretation P J)) by (field chosen).
 assert (SH:derives G (ArithmeticFusedFutureZeroImage.shared P J)) by (field chosen).
 assert (cc:derives G (V.costs O W P J w m B h)) by (field chosen).
 assert (MJ:derives G (conditions J)) by (field IN).
 assert (RM:derives G (R.room J (src W) m)) by (unfold R.room;repeat first [exact MJ|exact KM|field cc|field RC|apply and_intro]).
 assert (fixed:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W L0 J m)) by (unfold ArithmeticFusedFutureEnvironmentStep.fixed;repeat first [exact CM|exact RM|field MF|field RC|field cc|apply and_intro]).
 assert (nn:derives G (Le (Add n h) m)).
 { eapply transitive with (t:=Add w h);[apply ArithmeticAdditionOrder.left_monotone;field H|unfold m,M.visible;S.pick]. }
 assert (wm:derives G (Le w m)) by (unfold m,M.visible;S.pick).
 assert (all:derives G (F.models F0)).
 { unfold F.models;cbn [F0 instance F.source F.target F.prefixes F.maps F.construction F.ceiling F.depth F.arity];rewrite h0.
   repeat first [exact IN|exact fixed|exact nn|field H|field MF|field cc|field RC|solve [eapply transitive;[|exact wm];field H]|apply and_intro]. }
 assert (numbers:derives G (A.numbers F0)).
 { apply and_intro;[field MF|eapply transitive;[|field MF];apply ArithmeticUniformRawReplacement.environment_bound;field H]. }
 assert (R0:derives G (A.ready F0 T)).
 { apply and_intro;[exact all|apply and_intro;[field H|apply and_intro; (eapply transitive with (t:=w);[field H|field cc])]]. }
 assert (CV:derives G (ArithmeticFusedTerminalEnvironment.covers K (src W))).
 { unfold ArithmeticFusedTerminalEnvironment.covers;repeat first [solve [eapply transitive with (t:=w);[field H|field RC]]|apply and_intro]. }
 pose proof (ArithmeticFusedTerminalEnvironment.environment _ O K (src W) T z one k D n X E ltac:(field H) KM CV ltac:(field H)) as EK.
 pose proof (A.start _ F0 T R0 numbers ltac:(field H) EK) as started.
 assert (aligned:derives G (ArithmeticFusedFutureNaturality.aligned (tr W) L0 P)).
 { unfold ArithmeticFusedFutureNaturality.aligned;repeat first [exact (C.transport_conditions _ _ CM)|field MF|field IN|field cc|
    solve [eapply transitive;[|exact (C.source_syntax_include _ _ CM)];field RC]|
    solve [eapply transitive;[|exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ CM)];field RC]|apply and_intro]. }
 unfold ready;apply and_intro;[field started|apply and_intro;[field started|apply and_intro]].
 - apply and_intro;[exact aligned|field cc].
 - apply and_intro;[unfold ArithmeticFusedWorkerLeaves.setup;repeat first [field H|exact MJ|apply reflexive|field cc|apply and_intro]|apply and_intro;[exact SH|apply and_intro;assumption]].
Defined.
Definition construct G O K T w h k D n X E z B Y0 (old:derives G (start O K T w k D n X E z))
 (next:forall J f,mv G J f->forall W L0 P H,amt P=rn f h->derives J (ready (instance (rename_parameters f O) W L0 P H (rn f w) (rn f h)
 (rn f k) (rn f D) (rn f n) (rn f X) (rn f E) (rn f z)) (rn f w) (rn f h) (rn f B))->derives J (rename_formula f Y0)):derives G Y0.
Proof.
 apply (Y.construct G w h Y0);intros J f a L0 W ML.
 apply (V.construct J (rename_parameters f O) W (rn f w) (M.visible (rn f w) (rn f h)) (rn f B) (rn f h)).
 intros J' g b P H hh choice;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (j:=fun i=>g (f i)).
 assert (shift:mv G J' j) by (intros Z HZ;unfold j;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply b,a,HZ).
 pose proof (shift _ old) as st;rewrite start_ren in st.
 pose proof (b _ ML) as ML';rewrite Y.funded_ren,!ArithmeticEquality.rename_term_comp in ML'.
 rewrite M.visible_ren,!ArithmeticEquality.rename_term_comp in choice;rewrite ArithmeticEquality.rename_term_comp in hh.
 assert (o:rename_parameters g (rename_parameters f O)=rename_parameters j O) by (unfold j,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
 rewrite o in choice;eapply (next _ j shift _ _ P H);[exact hh|eapply bounds;[exact hh|exact st|exact ML'|exact choice]].
Defined.
End ArithmeticFusedFutureFrameModels.
Print Assumptions ArithmeticFusedFutureFrameModels.bounds.

Print Assumptions ArithmeticFusedFutureFrameModels.construct.
