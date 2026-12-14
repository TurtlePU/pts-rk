(** Uniform numerical inputs and a single offset observer for the entire
    descent through the projected source and endpoint binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticTypedSourceSuperReplayHeight ArithmeticParallelPassBounds ArithmeticBinderContextRoom
 ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticFixedOriginInterpretation ArithmeticSelectedDeclarationTransport
 ArithmeticPolynomialWorkerScope ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions
 ArithmeticTypingOffsetModelTelescope ArithmeticPositiveModelTelescope ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticOriginalModelExistence
 ArithmeticNormalizedModelExistence ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticProjectedBinderBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Import ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=ArithmeticPolynomialWorkerScope.capacity.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation rawb P:=(ArithmeticOffsetSubstitutionSetup.raw_source_bound (substitutions P)).
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst F:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero Zero (out_original F)(out_aux F) Zero Zero).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation upper:=ArithmeticTypingOffsetLimits.output_aux.
Local Opaque iterate.
Definition base v:=iterate 390 v.
Definition depth v:=iterate 347 v.
Definition data v:=iterate 307 v.
Definition cost:=height (upper (Var 0)(Var 1) Zero Zero).
Definition price B:=iterate cost B.
Definition priced G B h (BH:derives G (Le h B)):derives G (Le (upper B h Zero Zero) (price B)).
Proof.
 pose(s:=fun i:nat=>match i with 0=>B|_=>h end).
 pose proof (expression_bound (upper (Var 0)(Var 1) Zero Zero) G s B ltac:(intros [|i];[apply reflexive|exact BH])) as H.
 rewrite ArithmeticTypingOffsetLimitActions.output_aux_subst in H;exact H.
Qed.
Definition scope_price G x : derives G (Le (cap (data x)) (base x)).
Proof.
 pose proof (expression_bound (cap (Var 0)) G (fun _=>data x)(data x) ltac:(intros;apply reflexive)) as H.
 rewrite ArithmeticPolynomialWorkerScope.capacity_subst in H.
 change (derives G (Le (cap (data x)) (iterate 83 (data x)))).
 eapply transitive;[exact H|apply height_monotone;vm_compute;lia].
Qed.
Definition allocation P v:=And (ready P) (And (Le (base v) (src_bound P)) (And (Le (depth v)(amount P))
 (Le (out_aux_bound P) (price (base v))))).
Lemma allocation_ren P v f:rename_formula f (allocation P v)=allocation (ArithmeticTypingOffsetParameters.rename_parameters f P)(rn f v).
Proof. unfold allocation,base,depth,price;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!iterate_rename;reflexivity. Qed.
Definition local G P v n d E U c cv (M:derives G (allocation P v))
 (D:derives G (Le (Succ d)(depth v))) (E0:derives G (Le (extend E U)(depth v))) (N:derives G (Le (Add n d)(data v)))
 (U0:derives G (Le U (data v))) (T:derives G (typed (dst P) (Add n d) E U (srt c))) (NV:derives G (raw (dst P) Natural [c;cv])):
 derives G (ArithmeticProjectedBinderOffsets.local_data P (ArithmeticParallelPassBounds.raw v)(data v) n d E U c cv).
Proof.
 pose proof (and_left _ _ _ M) as mf;pose proof (and_left _ _ _ (and_right _ _ _ M)) as bs.
 pose proof (ArithmeticTypingOffsetModels.source_scope_bound _ P mf) as sc.
 assert (eb:derives G (Le (depth v)(base v))) by (apply height_monotone;lia).
 apply and_intro;[eapply transitive;[exact D|eapply and_left;do 2 eapply and_right;exact M]|apply and_intro].
 - eapply transitive;[exact E0|];eapply transitive;[exact eb|];eapply transitive;[exact bs|];eapply transitive;[exact sc|apply ArithmeticAdditionCancellation.extend_right].
 - apply and_intro;[|apply and_intro;[eapply transitive;[exact (scope_price _ _)|eapply transitive;[exact bs|exact sc]]|apply and_intro;[exact N|apply and_intro;[exact U0|apply and_intro;assumption]]]].
   eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|];eapply transitive;[|eapply transitive;[exact bs|]].
   + unfold base;apply height_monotone;lia.
   + eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound _ _ mf)|exact (ArithmeticOffsetSubstitutionCarrier.source_to_raw _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ mf))].
Qed.
Definition tail G v R N X (MR:derives G (model (base v) R (Succ (base v))))
 (MN:derives G (ArithmeticNormalizedFacts.model (base v) R (Succ (base v)) N (Succ (base v))))
 (go:forall J f F,ext G J f->derives J (allocation F (rn f v))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticTypingOffsetModelTelescope.with_models G (base v) R N (depth v) Zero Zero);[exact MR|exact MN|].
 unfold ArithmeticQuantifierBlocks.raise;pose (f:=fun i=>24+i);pose (F:=ArithmeticTypingOffsetModelTelescope.frame_instance (base v) R N (depth v) Zero Zero).
 eapply (go _ f F);[intros Y hy;apply under;exact (ArithmeticPositiveModelTelescope.push (ArithmeticTypingOffsetModelTelescope.requests (base v) R N (depth v) Zero Zero) G _ hy)|].
 assert (b:ArithmeticClauseFormula.up 24 (base v)=base (rn f v)) by (apply iterate_rename).
 assert (h:ArithmeticClauseFormula.up 24 (depth v)=depth (rn f v)) by (apply iterate_rename).
 match goal with |-derives ?K _=>pose (J:=K) end.
 apply and_intro;[apply here|apply and_intro].
 - change (derives J (Le (base (rn f v))(ArithmeticClauseFormula.up 24 (base v))));rewrite b;apply reflexive.
 - apply and_intro.
   + change (derives J (Le (depth (rn f v))(ArithmeticClauseFormula.up 24 (depth v))));rewrite h;apply reflexive.
   + change (derives J (Le (upper (ArithmeticClauseFormula.up 24 (base v))(ArithmeticClauseFormula.up 24 (depth v)) Zero Zero)(price (base (rn f v))))).
     rewrite b,h;apply priced;apply height_monotone;lia.
Qed.
Theorem construct G v X (go:forall J f F,ext G J f->derives J (allocation F (rn f v))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (base v) (Succ(base v)))|].
 match goal with |-derives (?V::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G V);pose proof (and_right _ _ _ (here K V)) as mm end.
 eapply ex_elim;[eapply (ArithmeticNormalizedModelExistence.exists_model _ (base (shift_term v)) (Var 0) (Succ (base (shift_term v))) (Succ (base (shift_term v))))|].
 match type of mm with derives ?J _=>match goal with |-derives (?V::?K) _=>pose (h:=ArithmeticSourceModelWitnesses.under_binder J V);pose proof (and_right _ _ _ (here K V)) as nn end end.
 unfold shift_formula;eapply (tail _ (shift_term (shift_term v)) (Var 1)(Var 0)).
 - pose proof (h _ mm) as a;unfold base,shift_term in *;rewrite model_rename in a;cbn [rename_term] in a;rewrite !iterate_rename in a;exact a.
 - unfold base,shift_term in *;rewrite !iterate_rename in nn;exact nn.
 - intros J f F w a;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
   eapply go;[exact (ArithmeticSourceStageSelection.compose _ _ _ _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h) w)|].
   unfold shift_term in a;rewrite !ArithmeticEquality.rename_term_comp in a;exact a.
Qed.
End ArithmeticProjectedBinderBudget.
Print Assumptions ArithmeticProjectedBinderBudget.local.
Print Assumptions ArithmeticProjectedBinderBudget.construct.
