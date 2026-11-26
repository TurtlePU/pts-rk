(** Keep the actual source checker and the purchased offset package as
    bounded object-language facts at every valuation of the price policy. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryFacts
 ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax ArithmeticNormalCallBounds ArithmeticHereditaryNormalSetup ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticEnvironmentInvariantProgram
 ArithmeticInterchangeCarrier ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticRawSubstitutionSetup ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticRawSubstitutionBounds
 ArithmeticScopeCarrier ArithmeticRawSubstitutionStatic ArithmeticOffsetSubstitutionSetup ArithmeticOffsetScopeOperations ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier ArithmeticCallSyntax
 ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticSelectedStampProgram ArithmeticSelectedStampStorage ArithmeticStampCopyProgram ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticSelectedStampWitness ArithmeticFusedSelectedPathStart ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSourceChecks.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation cond:=ArithmeticHereditaryNormalSetup.conditions. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation offsets:=ArithmeticOffsetSubstitutionSetup.conditions. Local Abbreviation coherent:=ArithmeticOffsetShiftCoherenceSetup.conditions. Local Abbreviation static:=ArithmeticRawSubstitutionStatic.static.
Local Abbreviation st:=subst_term. Local Abbreviation sc:=ArithmeticHereditaryNormalSetup.subst_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Ltac bounds0:=lazymatch goal with
 | |-bounded(ArithmeticCheckerFacts.model _ _ _)=>apply ArithmeticHornModelSubstitution.original_model_bounded
 | |-bounded(ArithmeticNormalizedFacts.model _ _ _ _ _)=>apply ArithmeticNeutralTraceSetup.normalized_bounded
 | |-bounded(ArithmeticHereditaryFacts.model _ _ _ _ _)=>apply ArithmeticHornModelSubstitution.hereditary_model_bounded
 | |-bounded(ArithmeticEnvironmentInvariantProgram.model _ _ _ _ _ _)=>apply ArithmeticEnvironmentInvariantProgram.model_bounded
 | |-bounded(ArithmeticOffsetShiftProgram.model _ _ _ _ _)=>apply ArithmeticOffsetShiftProgram.model_bounded
 | |-bounded(ArithmeticCheckerFacts.fact _ _ _ _)=>apply ArithmeticCheckerFacts.fact_bounded
 | |-bounded(Le _ _)=>apply bounded_le
 | |-bounded(Eq _ _)=>apply bounded_eq
 | |-bounded(And _ _)=>apply bounded_and;bounds0 end.
Lemma checker_bound P:bounded(cond P).
Proof. unfold cond,ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds;bounds0. Qed.
Lemma checker_sub P f:subst_formula f(cond P)=cond(sc f P).
Proof. unfold cond,ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds;cbn[subst_formula subst_term];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticNeutralTraceSetup.normalized_subst,
 ArithmeticHornModelSubstitution.hereditary_model_subst,ArithmeticEnvironmentInvariantProgram.model_subst,!ArithmeticCallSyntax.invoke_subst,ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Lemma coherent_sub P f:subst_formula f(coherent P)=coherent(ArithmeticOffsetShiftCoherenceSetup.subst_parameters f P).
Proof. unfold coherent,ArithmeticInterchangeCarrier.limit;cbn[subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticOffsetShiftProgram.model_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma static_sub P f:subst_formula f(static P)=static(ArithmeticRawSubstitutionSetup.subst_parameters f P).
Proof. unfold static;cbn[subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,coherent_sub,ArithmeticOffsetShiftEnvelopes.limit_subst,ArithmeticScopeCarrier.scope_limit_subst,
 ArithmeticSerializationBounds.limit_subst,ArithmeticRawSubstitutionBounds.limit_subst;reflexivity. Qed.
Lemma offsets_sub P f:subst_formula f(offsets P)=offsets(sp f P).
Proof. unfold offsets,ArithmeticOffsetScopeOperations.limit;cbn[subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,coherent_sub,static_sub,ArithmeticOffsetShiftEnvelopes.limit_subst,ArithmeticCallSyntax.invoke_subst,
 ArithmeticScopeCarrier.scope_limit_subst,ArithmeticShiftEnvelopes.limit_subst,ArithmeticSubstitutionTransportCarrier.limit_subst;reflexivity. Qed.
Lemma funded_sub X P w f:subst_formula f(fund X P w)=fund(sx f X)(sp f P)(ss f w).
Proof. unfold fund;cbn[subst_formula];rewrite offsets_sub,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma funded_bound X P w:bounded(fund X P w).
Proof. unfold fund,offsets,static,coherent;bounds0. Qed.
Definition models X w:=let R:=ArithmeticSelectedStampWitness.obs X in
 And(ArithmeticRankStampWitness.graph R(ArithmeticSelectedStampWitness.ranks X))
 (And(ArithmeticSelectedStampProgram.model(ArithmeticSelectedStampStorage.size R)(ArithmeticHereditaryNormalSetup.syntax_table R)(Succ(ArithmeticHereditaryNormalSetup.syntax_bound R))(ArithmeticSelectedStampWitness.selections X))
 (ArithmeticOccurrenceCopyDescent.models(ArithmeticFusedSelectedQuerySource.box w))).
Lemma models_bound X w:bounded(models X w).
Proof. unfold models,ArithmeticOccurrenceCopyDescent.models;apply bounded_and;[|apply bounded_and;[|apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|]]];
 apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded. Qed.
Lemma models_sub X w f:subst_formula f(models X w)=models(sx f X)(ss f w).
Proof. unfold models,ArithmeticRankStampWitness.graph,ArithmeticOccurrenceCopyDescent.models;cbn[subst_formula];rewrite ArithmeticRankedRedexProgram.model_subst,ArithmeticSelectedStampProgram.model_subst,
 ArithmeticHornModelSubstitution.original_model_subst,ArithmeticStampCopyProgram.model_subst;reflexivity. Qed.
End ArithmeticDevelopedSourceChecks.
Print Assumptions ArithmeticDevelopedSourceChecks.funded_sub.
