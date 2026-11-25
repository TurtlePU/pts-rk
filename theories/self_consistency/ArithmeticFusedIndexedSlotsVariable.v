(** The index of a compact variable replacement is determined by the
    worker's literal numeral, so its output has the named lookup row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryInversion ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticNaturalFunctionality ArithmeticFusedIndexedSlots.
Module ArithmeticFusedIndexedSlotsVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module P:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module H:=ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation var:=(unary TVar).
Local Abbreviation numeral K a i:=(fact (syntax_table K) (Succ (syntax_bound K)) Natural [a;i]).
Definition get_row G K r n E a i y (mk:derives G (conditions K)) (num:derives G (numeral K a i))
 (out:derives G (replaced K r n E (var a) y)):derives G (get K E i y).
Proof.
 pose (b:=worker_bound K);pose (R:=syntax_table K);pose (d:=Succ (syntax_bound K));pose (T:=worker_table K).
 pose proof (push 6 b G _ mk) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 6 b G _ num) as nn;unfold raise in nn;rewrite fact_rename in nn;cbn [map] in nn.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.replace_invert G TVar _ _ _ _ _ r n E a y (worker_model _ _ mk) out)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite get_rename.
 match goal with |-derives ?C _=>let args:=constr:(H.argument C P.replace_variable R d T (Succ b) (P.slot P.Replace)
   [Var 0;Var 1;Var 2;var (Var 3);Var 5] [r;n;E;var a;y]) in
 pose proof (args 2 eq_refl (here _ _)) as he;pose proof (args 3 eq_refl (here _ _)) as ha;pose proof (args 4 eq_refl (here _ _)) as hy;
 pose proof (H.recursive_premise C P.replace_variable R d T (Succ b) (P.query P.Replace [r;n;E;var a;y])
   0 (P.slot P.EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as row;
 pose proof (H.external_premise C P.replace_variable R d T (Succ b) (P.query P.Replace [r;n;E;var a;y])
   0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as ni end.
 cbn [nth] in ha;unfold up in ha;rewrite ArithmeticArgumentPruning.unary_rename in ha.
 match goal with |-derives ?C _=>
 assert (mi:derives C (numeral (up_parameters 6 K) (up 6 a) (Var 4))) by
  (eapply ArithmeticFactTransport.transport;[|exact ni];split;[exact (ArithmeticTreeDeductions.unary_injective _ TVar _ _ ha)|split;[apply eq_reflexivity|exact tt]]);
 pose proof (ArithmeticNaturalFunctionality.natural_unique C _ _ (up 6 a) (Var 4) (up 6 i)
   (original_model C (up_parameters 6 K) (under _ _ _ mm)) mi (under _ _ _ nn)) as ei end.
 eapply ArithmeticFactTransport.transport;[|exact row];split;[exact he|split;[exact ei|split;[exact hy|exact tt]]].
Defined.
End ArithmeticFusedIndexedSlotsVariable.
Print Assumptions ArithmeticFusedIndexedSlotsVariable.get_row.
