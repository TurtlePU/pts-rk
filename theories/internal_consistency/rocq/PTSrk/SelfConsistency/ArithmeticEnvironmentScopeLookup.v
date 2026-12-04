(** Both direct lookup cases in a scoped finite environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticTreeCodes ArithmeticTreeDeductions
  ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupFunctionality ArithmeticEnvironmentScopeSyntax ArithmeticEnvironmentScopeCases ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction.
Module ArithmeticEnvironmentScopeLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupFunctionality.ArithmeticEnvironmentLookupFunctionality
  ArithmeticEnvironmentScopeSyntax.ArithmeticEnvironmentScopeSyntax ArithmeticEnvironmentScopeCases.ArithmeticEnvironmentScopeCases
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition empty_branch G W R d T n k E i u (HM:derives G (model W R d T (Succ W)))
  (HL:derives G (fact T (Succ W) EnvGet [E;i;u])) :
  branch scope_empty G W R d T (Succ W) (query EnvScope [n;k;E]) (result R d n k i u).
Proof.
  pose proof (push 1 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 1 W G _ HL) as PL;unfold raise in PL;rewrite fact_rename in PL;cbn [map] in PL.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_empty R d T (Succ W) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 2 eq_refl (here _ _)) as HE end.
  eapply empty_get;[apply under;exact PM|].
  eapply transport;[|apply under;exact PL].
  split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition extension_branch G W R d T n k E i u (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (before (property W R d T) E))
  (HL:derives G (fact T (Succ W) EnvGet [E;i;u])) :
  branch scope_extension G W R d T (Succ W) (query EnvScope [n;k;E]) (result R d n k i u).
Proof.
  pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 W G _ HL) as PL;unfold raise in PL;rewrite fact_rename in PL;cbn [map] in PL.
  unfold branch,raise;rewrite result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_extension R d T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_extension R d T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_extension R d T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 2 eq_refl (here _ _)) as HE;
    pose proof (recursive_premise C scope_extension R d T (Succ W) (query EnvScope [n;k;E])
      0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    pose proof (external_premise C scope_extension R d T (Succ W) (query EnvScope [n;k;E])
      0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
    assert (Hchild:derives C (at_code (up 4 W) (up 4 R) (up 4 d) (up 4 T) (Var 2)))
      by (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]);
    assert (Hget:derives C (fact (up 4 T) (Succ (up 4 W)) EnvGet
      [binary GExtend (Var 2) (Var 3);up 4 i;up 4 u]))
      by (eapply transport;[|apply under;exact PL];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]);
    pose proof (extension_lookup C (up 4 W) (up 4 R) (up 4 d) (up 4 T)
      (Var 0) (Var 1) (Var 2) (Var 3) (up 4 i) (up 4 u) (under _ _ _ PM) Hchild HS HA Hget) as HB end.
  apply and_intro.
  - eapply right_equality;[exact HK|eapply and_left;exact HB].
  - eapply transport;[|eapply and_right;exact HB].
    split;[exact HN|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition point_step G W R d T E n k i u (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (before (property W R d T) E))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E]))
  (HL:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (result R d n k i u).
Proof. eapply cases;[|exact HM|exact HS].
  split;[exact (empty_branch G W R d T n k E i u HM HL)|].
  split;[exact (extension_branch G W R d T n k E i u HM HP HL)|exact tt]. Defined.
Definition at_step G W R d T E (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (before (property W R d T) E)) : derives G (at_code W R d T E).
Proof.
  pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_scoped G W R d T (HM:derives G (model W R d T (Succ W))) :
  derives G (All (property W R d T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W R d T)) end.
  apply here.
Defined.
Definition lookup_scoped G W R d T E n k i u (HM:derives G (model W R d T (Succ W)))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E]))
  (HL:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (result R d n k i u).
Proof.
  pose proof (all_elim G _ E (all_scoped G W R d T HM)) as HU;rewrite property_inst in HU.
  exact (use_at G W R d T E n k i u HU HS HL).
Defined.
End ArithmeticEnvironmentScopeLookup.
Print Assumptions ArithmeticEnvironmentScopeLookup.all_scoped.
Print Assumptions ArithmeticEnvironmentScopeLookup.lookup_scoped.
