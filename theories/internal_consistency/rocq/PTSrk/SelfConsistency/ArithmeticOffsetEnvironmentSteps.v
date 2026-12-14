(** Both original EnvScope clauses close the offset environment construction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentConstruction ArithmeticOffsetEnvironmentWitnesses.
Module ArithmeticOffsetEnvironmentSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax.
Definition empty_step G P d n k E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (BE:derives G (Le E (source_bound P))) :
 branch scope_empty G (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))
 (query EnvScope [n;k;E]) (certificate P d n k E).
Proof.
 pose proof (push 1 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (source_bound P) G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 1 (source_bound P) G _ BE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 unfold branch,raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
    pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 2 eq_refl (here _ _)) as HE end.
 eapply input_equal;[exact HE|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
 eapply ArithmeticOffsetEnvironmentConstruction.empty;[relax PM|relax PD| |].
 - apply under;exact (variable_bound 1 (source_bound P) G 0 ltac:(lia)).
 - eapply left_equality;[apply symmetry;exact HE|relax PE].
Defined.
Definition extension_step G P d n k E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HP:derives G (before (property P d) E)) (BK:derives G (Le k (source_bound P))) (BE:derives G (Le E (source_bound P))) :
 branch scope_extension G (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))
 (query EnvScope [n;k;E]) (certificate P d n k E).
Proof.
 pose proof (push 4 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (source_bound P) G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 4 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 (source_bound P) G _ BK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 4 (source_bound P) G _ BE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 unfold branch,raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
    pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 2 eq_refl (here _ _)) as HE;
   pose proof (recursive_premise C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (query EnvScope [n;k;E])
    0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
   pose proof (external_premise C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (query EnvScope [n;k;E])
    0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
   assert (IH:derives C (at_code (up_parameters 4 P) (up 4 d) (Var 2)))
    by (eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply first_bound]]);
   pose proof (use_at C (up_parameters 4 P) (up 4 d) (Var 2) (Var 0) (Var 1) IH HC) as Hparent end.
 eapply input_equal;[exact HE|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
 eapply ArithmeticOffsetEnvironmentWitnesses.extension;[relax PM|relax PD| | | |exact Hparent|exact HA].
 - apply under;exact (variable_bound 4 (source_bound P) G 0 ltac:(lia)).
 - eapply left_equality;[apply symmetry;exact HK|relax PK].
 - eapply left_equality;[apply symmetry;exact HE|relax PE].
Defined.
End ArithmeticOffsetEnvironmentSteps.
Print Assumptions ArithmeticOffsetEnvironmentSteps.empty_step.
Print Assumptions ArithmeticOffsetEnvironmentSteps.extension_step.
