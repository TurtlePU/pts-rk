(** Both literal source EnvScope clauses close append construction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticEnvironmentAppendConstruction ArithmeticEnvironmentAppendWitnesses.
Module ArithmeticEnvironmentAppendSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax.ArithmeticEnvironmentAppendSyntax.
Definition empty_step G P l E n k I (HM:derives G (conditions P)) (HE:derives G (source_scoped P n l E))
 (BI:derives G (Le I (source_bound P))) :
 branch scope_empty G (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))
 (query EnvScope [n;k;I]) (certificate P l E n k I).
Proof.
 pose proof (push 1 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (source_bound P) G _ HE) as PE;unfold raise in PE;rewrite source_scoped_rename in PE.
 pose proof (push 1 (source_bound P) G _ BI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
 unfold branch,raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
   [Var 0;Zero;atom GEmpty] [n;k;I] 0 eq_refl (here _ _)) as HN;
  pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
   [Var 0;Zero;atom GEmpty] [n;k;I] 1 eq_refl (here _ _)) as HK;
  pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
   [Var 0;Zero;atom GEmpty] [n;k;I] 2 eq_refl (here _ _)) as HI end.
 eapply input_equal;[exact HI|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
 eapply ArithmeticEnvironmentAppendConstruction.empty;[relax PM| |].
 - eapply transport;[|relax PE];split;[apply symmetry;exact HN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - eapply left_equality;[apply symmetry;exact HI|relax PI].
Defined.
Definition extension_step G P l E n k I (HM:derives G (conditions P)) (HE:derives G (source_scoped P n l E))
 (HP:derives G (before (property P l E) I)) (BK:derives G (Le k (source_bound P))) (BI:derives G (Le I (source_bound P))) :
 branch scope_extension G (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))
 (query EnvScope [n;k;I]) (certificate P l E n k I).
Proof.
 pose proof (push 4 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (source_bound P) G _ HE) as PE;unfold raise in PE;rewrite source_scoped_rename in PE.
 pose proof (push 4 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 (source_bound P) G _ BK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 4 (source_bound P) G _ BI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
 unfold branch,raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
   [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;I] 0 eq_refl (here _ _)) as HN;
  pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
   [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;I] 1 eq_refl (here _ _)) as HK;
  pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
   [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;I] 2 eq_refl (here _ _)) as HI;
  pose proof (recursive_premise C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (query EnvScope [n;k;I])
   0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
  pose proof (external_premise C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (query EnvScope [n;k;I])
   0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
  assert (HPrefix:derives C (source_scoped (up_parameters 4 P) (Var 0) (up 4 l) (up 4 E)))
   by (eapply transport;[|relax PE];split;[apply symmetry;exact HN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]);
  assert (IH:derives C (at_code (up_parameters 4 P) (up 4 l) (up 4 E) (Var 2)))
   by (eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply first_bound]]);
  pose proof (use_at C (up_parameters 4 P) (up 4 l) (up 4 E) (Var 2) (Var 0) (Var 1) IH HPrefix HC) as Hparent end.
 eapply input_equal;[exact HI|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
 eapply ArithmeticEnvironmentAppendWitnesses.extension;[relax PM|exact HPrefix| | |exact Hparent|exact HA].
 - eapply left_equality;[apply symmetry;exact HK|relax PK].
 - eapply left_equality;[apply symmetry;exact HI|relax PI].
Defined.
End ArithmeticEnvironmentAppendSteps.
Print Assumptions ArithmeticEnvironmentAppendSteps.empty_step.
Print Assumptions ArithmeticEnvironmentAppendSteps.extension_step.
