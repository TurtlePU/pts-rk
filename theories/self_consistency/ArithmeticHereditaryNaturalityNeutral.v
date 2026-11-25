(** Original Shift preserves a nonlambda head; both accepted neutral Apply
    outputs therefore admit the literal constructed application Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryFunctionSetup ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticInterchangeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryFunctionLeaves ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticShiftConstructors ArithmeticOperationLeaves.
Module ArithmeticHereditaryNaturalityNeutral.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax.
Definition neutral_branch G P tg cl args out r n k f g z w (HD:tg<>TLam)
 (EH:head cl=invoke Shift args) (EO:nth 2 args Zero=unary tg out)
 (HM:derives G (conditions P))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;Succ n;g;z;w])) :
 ArithmeticHornCases.branch cl G (completion_bound P) (completion_table P) (Succ (completion_bound P))
  (invoke Shift [k;unary tg f;g]) (Eq (binary TApp g z) w).
Proof.
 set (l:=local_count cl).
 pose proof (push l (completion_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push l (completion_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite fact_rename in PHT;cbn [map rename_term] in PHT.
 unfold ArithmeticHornCases.branch;fold l;unfold raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives ?C _=>pose proof (ArithmeticClauseArguments.argument C cl (completion_table P) (Succ (completion_bound P)) Shift args [k;unary tg f;g] 2 EH (here _ _)) as HE end.
 rewrite EO in HE;cbn [nth] in HE;fold l in HE.
 eapply transitivity;[apply binary_equal;[apply symmetry;exact HE|apply eq_reflexivity]|].
 eapply (ArithmeticHereditaryFunctionLeaves.neutral_value _ (function_parameters (up_parameters l P)) tg);[exact HD|eapply function_conditions;apply under;exact PHM|].
 eapply transport;[|apply under;exact PHT];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Definition neutral_output G P tg r n k f g z w (HD:tg<>TLam) (HM:derives G (conditions P))
 (HS:derives G (shifted P k (unary tg f) g))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;Succ n;g;z;w])) :
 derives G (Eq (binary TApp g z) w).
Proof.
 eapply ArithmeticHornCases.run;[|exact (ArithmeticConstructorInversion.shift_invert G tg (completion_bound P) (completion_table P) (Succ (completion_bound P)) k f g (completion_model G P HM) HS)].
 destruct tg;cbn [ArithmeticConstructorInversion.shift_cases];try exact tt;try (exfalso;apply HD;reflexivity).
 all: repeat split;try exact tt.
 all: match goal with
 | |- ArithmeticHornCases.branch ?cl _ _ _ _ _ _ =>
   first [eapply (neutral_branch _ P _ cl [Var 0;unary TSort (Var 1);unary TSort (Var 1)] (Var 1));[discriminate|reflexivity|reflexivity|exact HM|exact HT]
   |eapply (neutral_branch _ P _ cl [Var 0;unary TVar (Var 1);unary TVar (Var 1)] (Var 1));[discriminate|reflexivity|reflexivity|exact HM|exact HT]
   |eapply (neutral_branch _ P _ cl [Var 0;unary TVar (Var 1);unary TVar (Var 3)] (Var 3));[discriminate|reflexivity|reflexivity|exact HM|exact HT]
   |eapply (neutral_branch _ P _ cl [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4)] (pair_term (Var 3) (Var 4)));[discriminate|reflexivity|reflexivity|exact HM|exact HT]
   |eapply (neutral_branch _ P _ cl [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4)] (pair_term (Var 3) (Var 4)));[discriminate|reflexivity|reflexivity|exact HM|exact HT]]
 end.
Defined.
Definition neutral_value G P tg r n f u k g z w (HD:tg<>TLam) (HM:derives G (conditions P))
 (BV:derives G (Le (binary TApp (unary tg f) u) (worker_bound P))) (HK:derives G (Le k n))
 (HS:derives G (shifted P k (unary tg f) g)) (HU:derives G (shifted P k u z))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;Succ n;g;z;w])) :
 derives G (shifted P k (binary TApp (unary tg f) u) w).
Proof.
 pose proof (neutral_output G P tg r n k f g z w HD HM HS HT) as HE.
 assert (BT:derives G (Le (binary TApp g z) (worker_bound P))) by
  (eapply left_equality;[apply symmetry;exact HE|exact (worker_field G P Apply [r;Succ n;g;z;w] 4 HT)]).
 eapply (transport _ _ _ _ [k;binary TApp (unary tg f) u;binary TApp g z]);[|].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]].
 - eapply (ArithmeticShiftConstructors.node G AppNode);[exact (completion_model G P HM)|exact HS|exact HU|].
   eapply shift_bound;[exact HM| |exact BV|exact BT].
   apply forget_successor;exact (target_cutoff G P Apply [r;Succ n;g;z;w] 1 n k eq_refl HK HT).
Defined.
End ArithmeticHereditaryNaturalityNeutral.
Print Assumptions ArithmeticHereditaryNaturalityNeutral.neutral_output.
Print Assumptions ArithmeticHereditaryNaturalityNeutral.neutral_value.
