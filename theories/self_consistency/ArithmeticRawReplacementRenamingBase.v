(** Transport only the actual shared environment facts needed by the existing mapping and lifting laws. Recover raw variable lookup using original Natural functionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingMode StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementInversion ArithmeticSharedEnvironmentAgreement ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityOperations ArithmeticRawReplacementRenamingSyntax ArithmeticNaturalFunctionality ArithmeticTreeDeductions ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticRawReplacementRenamingBase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode ArithmeticRawReplacementRenamingSyntax.ArithmeticRawReplacementRenamingSyntax ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Section Cutoff.
Variable same : bool.
Local Abbreviation environment := (ArithmeticRawReplacementRenamingMode.environment same).
Local Abbreviation input := (ArithmeticRawReplacementRenamingMode.input same).
Local Abbreviation environment_rename := (ArithmeticRawReplacementRenamingMode.environment_rename same).
Local Abbreviation environment_subst := (ArithmeticRawReplacementRenamingMode.environment_subst same).
Local Abbreviation input_rename := (ArithmeticRawReplacementRenamingMode.input_rename same).
Local Abbreviation input_subst := (ArithmeticRawReplacementRenamingMode.input_subst same).
Local Abbreviation environment_bounded := (ArithmeticRawReplacementRenamingSyntax.environment_bounded same).
Local Abbreviation input_bounded := (ArithmeticRawReplacementRenamingSyntax.input_bounded same).
Local Abbreviation point := (ArithmeticRawReplacementRenamingSyntax.point same).
Local Abbreviation one_at := (ArithmeticRawReplacementRenamingSyntax.one_at same).
Local Abbreviation at_code := (ArithmeticRawReplacementRenamingSyntax.at_code same).
Local Abbreviation property := (ArithmeticRawReplacementRenamingSyntax.property same).
Local Abbreviation point_bounded := (ArithmeticRawReplacementRenamingSyntax.point_bounded same).
Local Abbreviation point_rename := (ArithmeticRawReplacementRenamingSyntax.point_rename same).
Local Abbreviation point_subst := (ArithmeticRawReplacementRenamingSyntax.point_subst same).
Local Abbreviation one_bounded := (ArithmeticRawReplacementRenamingSyntax.one_bounded same).
Local Abbreviation one_rename := (ArithmeticRawReplacementRenamingSyntax.one_rename same).
Local Abbreviation one_subst := (ArithmeticRawReplacementRenamingSyntax.one_subst same).
Local Abbreviation at_bounded := (ArithmeticRawReplacementRenamingSyntax.at_bounded same).
Local Abbreviation at_rename := (ArithmeticRawReplacementRenamingSyntax.at_rename same).
Local Abbreviation at_subst := (ArithmeticRawReplacementRenamingSyntax.at_subst same).
Local Abbreviation property_inst := (ArithmeticRawReplacementRenamingSyntax.property_inst same).
Local Abbreviation property_rename := (ArithmeticRawReplacementRenamingSyntax.property_rename same).
Local Abbreviation past_property := (ArithmeticRawReplacementRenamingSyntax.past_property same).
Local Abbreviation one_use := (ArithmeticRawReplacementRenamingSyntax.one_use same).
Local Abbreviation use_at := (ArithmeticRawReplacementRenamingSyntax.use_at same).
Local Abbreviation prior_value := (ArithmeticRawReplacementRenamingSyntax.prior_value same).

Definition get_fact G P T E i u (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HF:derives G (raw P T ArithmeticRawReplacementProgram.Get [E;i;u])) :
 derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvGet [E;i;u]).
Proof. exact (ArithmeticSharedEnvironmentAgreement.get_preserved G false true (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (worker_table P) E i u HR (worker_model G P HM) HF). Defined.
Definition map_fact G P T E F (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HF:derives G (raw P T ArithmeticRawReplacementProgram.Map [E;F])) :
 derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvShift [E;F]).
Proof. exact (ArithmeticSharedEnvironmentAgreement.map_preserved G false true (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (worker_table P) E F HR (worker_model G P HM) HF). Defined.
Definition environment_lift G mode P T k E F X Y (HM:derives G (conditions P)) (HR:derives G (model P T))
 (BK:derives G (Le (Succ (Succ k)) (worker_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P))) (BY:derives G (Le (lifted Y) (worker_bound P)))
 (HE:derives G (environment mode P k E F))
 (HX:derives G (raw P T ArithmeticRawReplacementProgram.Map [E;X]))
 (HY:derives G (raw P T ArithmeticRawReplacementProgram.Map [F;Y])) :
 derives G (environment mode P (Succ k) (lifted X) (lifted Y)).
Proof. eapply (ArithmeticRawReplacementRenamingMode.environment_lift _ same);
 [exact HM|exact BK|exact BX|exact BY|exact HE|eapply map_fact;[exact HM|exact HR|exact HX]|eapply map_fact;[exact HM|exact HR|exact HY]]. Defined.
Definition cutoff G P T n F s v k (HK:derives G (Le k n))
 (HF:derives G (replaced P T (Succ n) F s v)) : derives G (Le (Succ k) (worker_bound P)).
Proof. eapply transitive;[apply successor_monotone;exact HK|exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [Succ n;F;s;v] 0 HF)]. Defined.
Definition variable_get G P T n E a i v (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HN:derives G (ArithmeticCheckerFacts.fact (completion_table P) (Succ (completion_bound P)) Natural [a;i]))
 (HF:derives G (replaced P T n E (unary TVar a) v)) :
 derives G (raw P T ArithmeticRawReplacementProgram.Get [E;i;v]).
Proof.
 pose proof (push 5 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (worker_bound P) G _ HN) as PN;unfold raise in PN;rewrite ArithmeticCheckerFacts.fact_rename in PN;cbn [List.map] in PN.
 eapply run;[|exact (ArithmeticRawReplacementInversion.replace_invert G TVar _ _ _ _ _ n E a v HR HF)];split;[|exact tt].
 unfold branch,raise;rewrite raw_rename;cbn [List.map].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;v] 1 eq_refl (here _ _)) as HE;
 pose proof (argument C ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;v] 2 eq_refl (here _ _)) as HA;
 pose proof (argument C ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;v] 3 eq_refl (here _ _)) as HV;
 pose proof (recursive_premise C ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;v]) 0
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
 pose proof (external_premise C ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;v]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HY end.
 cbn [nth] in HA;unfold up in HA;rewrite unary_rename in HA.
 pose proof (unary_injective _ TVar _ _ HA) as EA.
 match goal with |-derives ?C _=>
 assert (N0:derives C (ArithmeticCheckerFacts.fact (up 5 (syntax_table P)) (Succ (up 5 (syntax_bound P))) Natural [up 5 a;Var 3])) by
 (eapply ArithmeticFactTransport.transport;[|exact HY];split;[exact EA|split;[apply eq_reflexivity|exact tt]]);
 pose proof (ArithmeticHereditaryNaturalityOperations.export C (up_parameters 5 P) Natural [up 5 a;Var 3] (under _ _ _ PM) N0) as NI;
 pose proof (ArithmeticNaturalFunctionality.natural_unique C _ _ (up 5 a) (up 5 i) (Var 3)
 (completion_model C (up_parameters 5 P) (under _ _ _ PM)) (under _ _ _ PN) NI) as EI end.
 eapply ArithmeticFactTransport.transport;[|exact HX].
 split;[exact HE|split;[apply symmetry;exact EI|split;[exact HV|exact tt]]].
Defined.
Definition variable_lookup G P T n E a i v (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HN:derives G (ArithmeticCheckerFacts.fact (completion_table P) (Succ (completion_bound P)) Natural [a;i]))
 (HF:derives G (replaced P T n E (unary TVar a) v)) :
 derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvGet [E;i;v]).
Proof. eapply get_fact;[exact HM|exact HR|eapply variable_get;[exact HM|exact HR|exact HN|exact HF]]. Defined.

End Cutoff.
End ArithmeticRawReplacementRenamingBase.
