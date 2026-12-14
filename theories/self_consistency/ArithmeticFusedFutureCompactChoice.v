(** Put the finite shift models, rank-one recomputation and application lookup
    inside a single compact source worker. Its construction and transport
    models are allocated before the final prefix observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryProgram ArithmeticTypedModelSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionModels ArithmeticWorkerConstructionModelSyntax ArithmeticWorkerConstructionOperations ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureMapChoice.
Module ArithmeticFusedFutureCompactChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module L:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Module M:=ArithmeticFusedFutureMapChoice.ArithmeticFusedFutureMapChoice.
Module S:=ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Module T:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rn:=rename_term.
Definition get m:=(ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [m;m;m]).
Local Abbreviation src:=C.source.
Lemma get_ren m f:rn f (get m)=get (rn f m).
Proof. unfold get,ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Local Opaque M.visible M.carriers R.cost get.
Definition budget w h:=let m:=M.visible w h in S.sum [w;R.cost m;get m;M.carriers w h].
Definition capacities L0 K w h:=let m:=M.visible w h in And (Le (L.target_bound L0) (worker_bound K)) (And (Le (L.completion_bound L0) (syntax_bound K))
 (And (Le (R.cost m) (syntax_bound K)) (And (Le (R.cost m) (worker_bound K)) (And (Le (R.cost m) (normal_bound K))
 (And (Le (get m) (worker_bound K)) (And (Le w (syntax_bound K)) (And (Le w (worker_bound K)) (And (Le w (normal_bound K)) (Le w (entry_bound K)))))))))).
Definition funded L0 W w h:=And (M.ready L0 w h) (And (C.conditions W) (capacities L0 (src W) w h)).
Lemma budget_ren w h f:rn f (budget w h)=budget (rn f w) (rn f h).
Proof. unfold budget,S.sum;cbn [fold_right rename_term];rewrite R.cost_ren,get_ren,M.carriers_ren,!M.visible_ren;reflexivity. Qed.
Lemma cap_ren L0 K w h f:rename_formula f (capacities L0 K w h)=capacities (L.rename_parameters f L0) (rename_parameters f K) (rn f w) (rn f h).
Proof. unfold capacities;cbn [rename_formula];rewrite R.cost_ren,get_ren,!M.visible_ren;reflexivity. Qed.
Lemma funded_ren L0 W w h f:rename_formula f (funded L0 W w h)=funded (L.rename_parameters f L0) (C.rename_parameters f W) (rn f w) (rn f h).
Proof. unfold funded;cbn [rename_formula];rewrite M.ready_ren,C.conditions_rename,cap_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition read G L0 w h R0 A U I (H:derives G (M.ready L0 w h)):derives G (capacities L0 (T.instance (budget w h) R0 A U I) w h).
Proof.
 pose (b:=budget w h). assert (bounds:forall t,S.position t [w;R.cost (M.visible w h);get (M.visible w h);M.carriers w h]->derives G (Le t b)) by (intros t H0;exact (S.component G _ _ H0)).
 assert (C:derives G (Le (M.carriers w h) b)) by (apply bounds;repeat first [apply S.first|apply S.further]).
 assert (one:derives G (Le w b)) by (apply bounds, S.first).
 assert (two:derives G (Le (R.cost (M.visible w h)) b)) by (apply bounds,S.further,S.first).
 assert (three:derives G (Le (get (M.visible w h)) b)) by (apply bounds,S.further,S.further,S.first).
 unfold capacities;change (T.instance (budget w h) R0 A U I) with (T.instance b R0 A U I).
 assert (sb:derives G (Le b (T.syntax_limit b))) by apply T.syntax_cover.
 assert (nb:derives G (Le b (T.normal_limit b))) by apply T.normal_cover.
 assert (eb:derives G (Le b (T.entry_limit b))) by apply T.entry_cover.
 assert (tv:derives G (Le (L.target_bound L0) b)) by (eapply transitive;[|exact C];field H).
 assert (cv:derives G (Le (L.completion_bound L0) b)) by (eapply transitive;[|exact C];field H).
 repeat first [exact one|exact two|exact three|exact tv|eapply transitive with (t:=b);[first [exact one|exact two|exact cv]|first [exact sb|exact nb|exact eb]]|apply and_intro].
Defined.
Definition construction G K X (H:derives G (conditions K))
 (next:forall J f,mv G J f->forall W,src W=rename_parameters f K->derives J (C.conditions W)->derives J (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact (ArithmeticWorkerConstructionModels.construct G K H)].
 eapply (next _ (fun i=>19+i) (ArithmeticFusedZeroFrameWitnesses.raised 19 _ G _) _);[|apply here];reflexivity. Defined.
Definition from_maps G L0 w h X (ML:derives G (M.ready L0 w h))
 (next:forall J f,mv G J f->forall W,derives J (funded (L.rename_parameters f L0) W (rn f w) (rn f h))->derives J (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (budget w h) X);intros J f a R0 A U I HM _.
 rewrite budget_ren in HM. pose (K:=T.instance (budget (rn f w) (rn f h)) R0 A U I).
 assert (HK:derives J (conditions K)) by (apply T.ready;exact HM).
 pose proof (a _ ML) as LM;rewrite M.ready_ren in LM.
 pose proof (read _ _ _ _ R0 A U I LM) as HC.
 apply (construction _ K _ HK);intros J' g b W EQ HW;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (next _ (fun i=>g (f i))).
 - intros Y HY;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply b,a,HY.
 - pose proof (b _ LM) as LM';rewrite M.ready_ren,!ArithmeticEquality.rename_term_comp in LM'.
   pose proof (b _ HC) as HC';rewrite cap_ren,!ArithmeticEquality.rename_term_comp in HC'.
   unfold L.rename_parameters in *;rewrite L.map_parameters_compose in LM',HC'.
   assert (rr:L.map_parameters (fun t=>rn g (rn f t)) L0=L.map_parameters (rn (fun j=>g (f j))) L0) by (apply L.map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
   rewrite rr in LM',HC'.
   apply and_intro;[exact LM'|apply and_intro;[exact HW|rewrite EQ;exact HC']].
Defined.
Definition construct G w h X
 (next:forall J f,mv G J f->forall L0 W,derives J (funded L0 W (rn f w) (rn f h))->derives J (rename_formula f X)):derives G X.
Proof.
 apply (M.construct G w h X);intros J f a L0 LM.
 apply (from_maps _ L0 (rn f w) (rn f h) _ LM);intros J' g b W HW;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (next _ (fun i=>g (f i)));[intros Y HY;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply b,a,HY|rewrite !ArithmeticEquality.rename_term_comp in HW;exact HW].
Defined.
End ArithmeticFusedFutureCompactChoice.
Print Assumptions ArithmeticFusedFutureCompactChoice.construct.
