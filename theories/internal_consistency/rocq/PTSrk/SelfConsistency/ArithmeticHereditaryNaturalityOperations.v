(** Bounds, model export and original variable-lookup extraction for naturality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryFunctionSetup ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticInterchangeCarrier.
Module ArithmeticHereditaryNaturalityOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax.
Definition function_parameters P:=ArithmeticHereditaryFunctionSetup.HereditaryFunctionParameters
 (syntax_bound P) (worker_bound P) (syntax_table P) (worker_table P).
Definition function_conditions G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFunctionSetup.conditions (function_parameters P)).
Proof. apply and_intro;[exact (original_model G P HM)|exact (worker_model G P HM)]. Defined.
Definition worker_field G P op xs i (H:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) xs)) : derives G (Le (nth i xs Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G _ _ _ xs i H). Defined.
Definition export G P op xs (HM:derives G (conditions P)) (HF:derives G (fact (syntax_table P) (Succ (syntax_bound P)) op xs)) :
 derives G (fact (completion_table P) (Succ (completion_bound P)) op xs).
Proof. exact (ArithmeticEnvironmentMapOperations.export G (base P) op xs (map_conditions G P HM) HF). Defined.
Definition shift_bound G P k u v (HM:derives G (conditions P)) (BK:derives G (Le k (worker_bound P)))
 (BU:derives G (Le u (worker_bound P))) (BV:derives G (Le v (worker_bound P))) : derives G (Le (invoke Shift [k;u;v]) (completion_bound P)).
Proof. eapply ArithmeticInterchangeCarrier.head_bound;[exact (ArithmeticEnvironmentMapSetup.completion_capacity G (base P) (map_conditions G P HM))|exact BK|exact BU|exact BV]. Defined.
Definition target_cutoff G P op xs j n k (E:nth j xs Zero=Succ n) (HK:derives G (Le k n))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) xs)) : derives G (Le (Succ k) (worker_bound P)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;exact HK|];rewrite <-E;exact (worker_field G P op xs j HF). Defined.
Definition variable_get G P r n E a i v (HM:derives G (conditions P))
 (HN:derives G (fact (completion_table P) (Succ (completion_bound P)) Natural [a;i]))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TVar a;v])) :
 derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;v]).
Proof.
 pose proof (push 6 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (worker_bound P) G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map] in PN.
 eapply run;[|exact (replace_invert G TVar _ _ _ _ _ r n E a v (worker_model G P HM) HF)].
 split;[|exact tt].
 unfold branch,raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 2 eq_refl (here _ _)) as HE;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 3 eq_refl (here _ _)) as HA;
    pose proof (argument C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 4 eq_refl (here _ _)) as HV;
    pose proof (recursive_premise C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;unary TVar a;v]) 0 (slot EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (external_premise C replace_variable (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;unary TVar a;v]) 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HY end.
  cbn [nth] in HA;unfold up in HA;rewrite unary_rename in HA.
  pose proof (unary_injective _ TVar _ _ HA) as EA.
 match goal with |-derives ?C _=>
  assert (N0:derives C (fact (up 6 (syntax_table P)) (Succ (up 6 (syntax_bound P))) Natural [up 6 a;Var 4])) by
   (eapply transport;[|exact HY];split;[exact EA|split;[apply eq_reflexivity|exact tt]]);
  pose proof (export C (up_parameters 6 P) Natural [up 6 a;Var 4] (under _ _ _ PM) N0) as NI;
  pose proof (ArithmeticNaturalFunctionality.natural_unique C _ _ (up 6 a) (up 6 i) (Var 4)
   (completion_model C (up_parameters 6 P) (under _ _ _ PM)) (under _ _ _ PN) NI) as EI
 end.
 eapply transport;[|exact HX].
 split;[exact HE|split;[apply symmetry;exact EI|split;[exact HV|exact tt]]].
Defined.
End ArithmeticHereditaryNaturalityOperations.
Print Assumptions ArithmeticHereditaryNaturalityOperations.variable_get.
