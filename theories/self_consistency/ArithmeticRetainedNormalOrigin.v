(** Construct a bounded earlier normal typing for a retained lambda.
    The new least typing/normality table is priced from its original scope;
    its existence is proved, and the observed final normality is reflected. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence
 ArithmeticFiniteSetActions ArithmeticRawNormalRecoverySyntax ArithmeticOffsetNormalReflection ArithmeticRelativeModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetShiftCoherenceSetup ArithmeticFixedOriginSyntax ArithmeticRetainedLambdaOrigin
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticRetainedNormalOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition budget P:=Add (src_bound P) (ArithmeticRawNormalRecoverySyntax.limit (scope_bound P)).
Definition model P Q:=ArithmeticNormalizedFacts.model (budget P) (scope_table P) (Succ (scope_bound P)) Q (Succ (budget P)).
Definition normal P Q n t:=ArithmeticNormalizedFacts.fact Q (Succ (budget P)) ArithmeticNormalizedProgram.Normal [n;t].
Definition typed P Q n D t A:=ArithmeticNormalizedFacts.fact Q (Succ (budget P)) ArithmeticNormalizedProgram.Typing [n;D;t;A].
Definition point P Q m D d u V t A:=And (ArithmeticRetainedLambdaOrigin.point P m D d u V t A)
 (And (typed P Q m D t A) (normal P Q m t)).
Definition result P Q m D d u V:=exists_block 2 (src_bound P)
 (point (up_parameters 2 P) (up 2 Q) (up 2 m) (up 2 D) (up 2 d) (up 2 u) (up 2 V) (Var 1) (Var 0)).
Definition certificate P m D d u V:=BEx (ArithmeticFiniteSetActions.capacity (Succ (budget P)))
 (And (model (rename_parameters Datatypes.S P) (Var 0))
 (result (rename_parameters Datatypes.S P) (Var 0) (shift_term m) (shift_term D) (shift_term d) (shift_term u) (shift_term V))).
Lemma budget_ren P f:rename_term f (budget P)=budget (rename_parameters f P).
Proof. unfold budget;cbn [rename_term];rewrite ArithmeticRawNormalRecoverySyntax.limit_rename;reflexivity. Qed.
Local Opaque budget.
Lemma model_ren P Q f:rename_formula f (model P Q)=model (rename_parameters f P) (rename_term f Q).
Proof. unfold model;rewrite ArithmeticNormalizedFacts.model_rename,budget_ren;reflexivity. Qed.
Lemma point_ren P Q m D d u V t A f:rename_formula f (point P Q m D d u V t A)=
 point (rename_parameters f P) (rename_term f Q) (rename_term f m) (rename_term f D) (rename_term f d)
 (rename_term f u) (rename_term f V) (rename_term f t) (rename_term f A).
Proof. unfold point,typed,normal;cbn [rename_formula];rewrite ArithmeticRetainedLambdaOrigin.point_ren,!ArithmeticNormalizedFacts.fact_rename.
 cbn [rename_term];rewrite budget_ren;reflexivity. Qed.
Local Transparent budget.
Lemma result_ren P Q m D d u V f:rename_formula f (result P Q m D d u V)=
 result (rename_parameters f P) (rename_term f Q) (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f u) (rename_term f V).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition reflection P N Q i:=match i with
 |0=>scope_bound P|1=>scope_table P|2=>budget P|3=>Q|4=>offset_bound P|5=>offset_table P
 |6=>ArithmeticHereditaryNormalSetup.normal_bound N|7=>ArithmeticHereditaryNormalSetup.normal_table N
 |8=>ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)|9=>Succ (offset_bound P)
 |10=>ArithmeticHereditaryNormalSetup.syntax_table N|_=>Succ (ArithmeticHereditaryNormalSetup.syntax_bound N) end.
Definition reflection_models G P N Q (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HQ:derives G (model P Q)):
 derives G (ArithmeticOffsetNormalReflection.models (reflection P N Q)).
Proof.
 unfold ArithmeticOffsetNormalReflection.models;cbn [reflection].
 apply and_intro;[exact (ArithmeticTypingOffsetModels.scope_original _ _ HP)|apply and_intro;[exact HQ|]].
 apply and_intro;[|apply and_intro;[exact (ArithmeticHereditaryNormalSetup.normal_model _ _ HN)|unfold budget;apply ArithmeticDigitBounds.extend_left]].
 exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticTypingOffsetModels.coherence_conditions _ _ HP)).
Defined.
Definition enrich G P N Q m D d u V t A l (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HQ:derives G (model P Q))
 (H:derives G (ArithmeticRetainedLambdaOrigin.point P m D d u V t A))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal N l u)):derives G (point P Q m D d u V t A).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ H)) as old.
 apply and_intro;[exact H|apply and_intro].
 - eapply (ArithmeticRelativeModelCarrier.two_model_fact G (src_bound P) (budget P) (src_bound P) (scope_bound P)
    (src_original P) (scope_table P) (src_aux P) Q ArithmeticNormalizedProgram.Typing [m;D;t;A]);
   [unfold budget;apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ HP)|
    exact (ArithmeticTypingOffsetSetup.source_original _ _ HP)|exact (ArithmeticTypingOffsetModels.scope_original _ _ HP)|
    exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ HP)|exact HQ|exact old].
 - eapply (ArithmeticOffsetNormalReflection.reflect _ (reflection P N Q) true t m Zero d u l);
   [exact (reflection_models _ _ _ _ HP HN HQ)|exact (ArithmeticTypingOffsetCarrier.typed_subject _ _ _ _ _ _ HP old)|
    field (and_left _ _ _ H)|exact NF].
Defined.
Definition recover G P N Q m D d u V l (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HQ:derives G (model P Q))
 (H:derives G (ArithmeticRetainedLambdaOrigin.result P m D d u V))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal N l u)):derives G (result P Q m D d u V).
Proof.
 pose proof (push 2 (src_bound P) G _ HP) as pp;unfold raise in pp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pp.
 pose proof (push 2 (src_bound P) G _ HN) as nn;unfold raise in nn;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in nn.
 pose proof (push 2 (src_bound P) G _ HQ) as qq;unfold raise in qq;rewrite model_ren in qq.
 pose proof (push 2 (src_bound P) G _ NF) as nf;unfold raise in nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf.
 unfold result;eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 eapply enrich;[apply under;exact pp|apply under;exact nn|apply under;exact qq|apply here|apply under;exact nf].
Defined.
Definition construct G P N m D d u V l (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (H:derives G (ArithmeticRetainedLambdaOrigin.result P m D d u V))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal N l u)):derives G (certificate P m D d u V).
Proof.
 pose (B:=ArithmeticFiniteSetActions.capacity (Succ (budget P))).
 pose proof (push 1 B G _ HP) as pp;unfold raise in pp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pp.
 pose proof (push 1 B G _ HN) as nn;unfold raise in nn;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in nn.
 pose proof (push 1 B G _ H) as hh;unfold raise in hh;rewrite ArithmeticRetainedLambdaOrigin.result_ren in hh.
 pose proof (push 1 B G _ NF) as nf;unfold raise in nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf.
 unfold certificate;eapply (ArithmeticBoundedBlockMapping.map_block 1 B);
 [|exact (ArithmeticNormalizedModelExistence.exists_model G (budget P) (scope_table P) (Succ (scope_bound P)) (Succ (budget P)))].
 apply and_intro;[|eapply recover;[apply under;exact pp|apply under;exact nn| |apply under;exact hh|apply under;exact nf]];
 unfold model;rewrite <-budget_ren;apply here.
Defined.
End ArithmeticRetainedNormalOrigin.
Print Assumptions ArithmeticRetainedNormalOrigin.enrich.
Print Assumptions ArithmeticRetainedNormalOrigin.construct.
