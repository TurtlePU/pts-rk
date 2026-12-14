(** Both direct lookup cases in a scoped finite environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticTreeCodes ArithmeticTreeDeductions
  ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupFunctionality ArithmeticEnvironmentScopeSyntax.
Module ArithmeticEnvironmentScopeCases.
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
  ArithmeticEnvironmentScopeSyntax.ArithmeticEnvironmentScopeSyntax.
Definition empty_case G step W R d T i u :
  branch (clause step) G W R d T (Succ W) (query EnvGet [atom GEmpty;i;u]) Bot.
Proof.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step]
      [atom GEmpty;i;u] 0 (head_exact step) (here _ _)) as HE end.
  cbn [nth] in HE;unfold up in HE;unfold atom in HE;rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.numeral_rename in HE.
  eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|exact HE].
Defined.
Definition empty_get G W R d T i u (HM:derives G (model W R d T (Succ W)))
  (HF:derives G (fact T (Succ W) EnvGet [atom GEmpty;i;u])) : derives G Bot.
Proof. eapply cases;[|exact HM|exact HF].
  split;[exact (empty_case G false W R d T i u)|].
  split;[exact (empty_case G true W R d T i u)|exact tt]. Defined.
Definition node_case G step W R d T n k E a i u
  (HU:derives G (at_code W R d T E))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E]))
  (HA:derives G (ArithmeticCheckerFacts.fact R d Scope [n;a])) :
  branch (clause step) G W R d T (Succ W) (query EnvGet [binary GExtend E a;i;u])
    (result R d n (Succ k) i u).
Proof.
  unfold branch;set (m:=local_count (body (clause step))) in *.
  pose proof (push m W G _ HU) as PU;unfold raise in PU;rewrite at_rename in PU.
  pose proof (push m W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (push m W G _ HA) as PA;unfold raise in PA;rewrite ArithmeticCheckerFacts.fact_rename in PA;cbn [map] in PA.
  unfold raise;rewrite result_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [binary GExtend E a;i;u] 0 (head_exact step) (here _ _)) as HE;
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [binary GExtend E a;i;u] 1 (head_exact step) (here _ _)) as HI;
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [binary GExtend E a;i;u] 2 (head_exact step) (here _ _)) as HO end.
  cbn [nth] in HE,HI,HO;unfold up in HE;rewrite binary_rename in HE.
  destruct step.
  - cbn [clause index output] in *;unfold m in *;cbn [local_count] in *.
    match goal with |-derives ?C _=>
      pose proof (recursive_premise C get_successor R d T (Succ W)
        (query EnvGet [binary GExtend E a;i;u]) 0 (slot EnvGet) [Var 0;Var 2;Var 3]
        ltac:(cbn;lia) eq_refl (here _ _)) as HC;
      assert (HG:derives C (fact (up 4 T) (Succ (up 4 W)) EnvGet [up 4 E;Var 2;up 4 u]))
        by (eapply transport;[|exact HC];split;[eapply binary_first;exact HE|split;[apply eq_reflexivity|split;[exact HO|exact tt]]]);
      pose proof (use_at C (up 4 W) (up 4 R) (up 4 d) (up 4 T) (up 4 E) (up 4 n) (up 4 k) (Var 2) (up 4 u)
        (under _ _ _ PU) (under _ _ _ PS) HG) as HB end.
    apply and_intro;[|eapply and_right;exact HB].
    eapply left_equality;[apply successor;exact HI|].
    apply successor_monotone;eapply and_left;exact HB.
  - cbn [clause index output] in *;unfold m in *;cbn [local_count] in *.
    apply and_intro.
    + eapply left_equality;[apply successor;exact HI|apply successor_monotone,zero].
    + eapply transport;[|apply under;exact PA].
      split;[apply eq_reflexivity|split;[|exact tt]].
      eapply transitivity;[apply symmetry;eapply binary_second;exact HE|exact HO].
Defined.
Definition extension_lookup G W R d T n k E a i u
  (HM:derives G (model W R d T (Succ W))) (HU:derives G (at_code W R d T E))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E]))
  (HA:derives G (ArithmeticCheckerFacts.fact R d Scope [n;a]))
  (HL:derives G (fact T (Succ W) EnvGet [binary GExtend E a;i;u])) :
  derives G (result R d n (Succ k) i u).
Proof. eapply cases;[|exact HM|exact HL].
  split;[exact (node_case G false W R d T n k E a i u HU HS HA)|].
  split;[exact (node_case G true W R d T n k E a i u HU HS HA)|exact tt]. Defined.
End ArithmeticEnvironmentScopeCases.
Print Assumptions ArithmeticEnvironmentScopeCases.empty_get.
Print Assumptions ArithmeticEnvironmentScopeCases.extension_lookup.
