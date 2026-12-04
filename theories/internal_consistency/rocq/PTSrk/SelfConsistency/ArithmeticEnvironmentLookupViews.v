(** Direct lookup in finite substitution environments. Both predecessor
    inversion and zero lookup are deductions from the literal least graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticEnvironmentLookupViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.
Definition zero_case G V R d T h E a u :
  branch get_zero G V R d T h (query EnvGet [binary GExtend E a;Zero;u]) (Eq u a).
Proof.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C get_zero R d T h (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);Zero;Var 1] [binary GExtend E a;Zero;u] 0 eq_refl (here _ _)) as HI;
    pose proof (argument C get_zero R d T h (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);Zero;Var 1] [binary GExtend E a;Zero;u] 2 eq_refl (here _ _)) as HO end.
  cbn [nth] in HI,HO;unfold up in HI;rewrite binary_rename in HI.
  eapply transitivity;[apply symmetry;exact HO|eapply binary_second;exact HI].
Defined.
Definition successor_rejects_zero G V R d T h E u A :
  branch get_successor G V R d T h (query EnvGet [E;Zero;u]) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C get_successor R d T h (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [E;Zero;u] 1 eq_refl (here _ _)) as HI end.
  cbn [nth up rename_term] in HI.
  eapply imp_elim;[apply arithmetic,successor_nonzero|exact HI].
Defined.
Definition zero_rejects_successor G V R d T h E i u A :
  branch get_zero G V R d T h (query EnvGet [E;Succ i;u]) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C get_zero R d T h (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);Zero;Var 1] [E;Succ i;u] 1 eq_refl (here _ _)) as HI end.
  cbn [nth up rename_term] in HI.
  eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact HI].
Defined.
Definition successor_case G V R d T h E a i u :
  branch get_successor G V R d T h (query EnvGet [binary GExtend E a;Succ i;u])
    (fact T h EnvGet [E;i;u]).
Proof.
  unfold branch,raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C get_successor R d T h (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [binary GExtend E a;Succ i;u] 0 eq_refl (here _ _)) as HE;
    pose proof (argument C get_successor R d T h (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [binary GExtend E a;Succ i;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C get_successor R d T h (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [binary GExtend E a;Succ i;u] 2 eq_refl (here _ _)) as HU;
    pose proof (recursive_premise C get_successor R d T h (query EnvGet [binary GExtend E a;Succ i;u])
      0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC end.
  cbn [nth] in HE,HI,HU;unfold up in HE;rewrite binary_rename in HE.
  cbn [up rename_term] in HI.
  eapply transport;[|exact HC].
  split;[eapply binary_first;exact HE|].
  split;[eapply imp_elim;[apply arithmetic,successor_injective|exact HI]|].
  split;[exact HU|exact tt].
Defined.
Definition zero_value G V R d T h E a u (HM:derives G (model V R d T h))
  (HF:derives G (fact T h EnvGet [binary GExtend E a;Zero;u])) : derives G (Eq u a).
Proof. eapply cases;[|exact HM|exact HF].
  split;[apply zero_case|split;[eapply successor_rejects_zero|exact tt]]. Defined.
Definition successor_view G V R d T h E a i u (HM:derives G (model V R d T h))
  (HF:derives G (fact T h EnvGet [binary GExtend E a;Succ i;u])) :
  derives G (fact T h EnvGet [E;i;u]).
Proof. eapply cases;[|exact HM|exact HF].
  split;[apply zero_rejects_successor|split;[apply successor_case|exact tt]]. Defined.
End ArithmeticEnvironmentLookupViews.
Print Assumptions ArithmeticEnvironmentLookupViews.zero_value.
Print Assumptions ArithmeticEnvironmentLookupViews.successor_view.
