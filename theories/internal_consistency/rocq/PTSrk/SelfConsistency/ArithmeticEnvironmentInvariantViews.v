(** Inverting the literal finite entry invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors.
Module ArithmeticEnvironmentInvariantViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticEnvironmentInvariantProgram.ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors.ArithmeticEnvironmentInvariantConstructors.
Definition result op R d T h n E u:=And (fact T h n E) (ArithmeticCheckerFacts.fact R d op [n;u]).
Lemma result_rename op R d T h n E u f : rename_formula f (result op R d T h n E u)=
  result op (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f h)
    (rename_term f n) (rename_term f E) (rename_term f u).
Proof. unfold result;cbn [rename_formula];rewrite fact_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition empty_case G W R d T h n E u A :
  branch empty_rule G W R d T h (query n (binary GExtend E u)) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C empty_rule R d T h Context
    [Var 0;atom GEmpty] [n;binary GExtend E u] 1 eq_refl (here _ _)) as HE end.
  cbn [nth] in HE;unfold up in HE;rewrite binary_rename in HE.
  eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|apply symmetry;exact HE].
Defined.
Definition extension_case G op W R d T h n E u :
  branch (extension_rule op) G W R d T h (query n (binary GExtend E u)) (result op R d T h n E u).
Proof.
  unfold branch,raise;rewrite extension_size,result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (extension_rule op) R d T h Context
      [Var 0;binary GExtend (Var 1) (Var 2)] [n;binary GExtend E u] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C (extension_rule op) R d T h Context
      [Var 0;binary GExtend (Var 1) (Var 2)] [n;binary GExtend E u] 1 eq_refl (here _ _)) as HE;
    pose proof (recursive_premise C (extension_rule op) R d T h (query n (binary GExtend E u))
      0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HP;
    pose proof (external_premise C (extension_rule op) R d T h (query n (binary GExtend E u))
      0 op [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HU end.
  rewrite extension_size in HN,HE,HP,HU;cbn [nth] in HN,HE;unfold up in HE;rewrite binary_rename in HE.
  apply and_intro;unfold fact.
  - eapply transport;[|exact HP];split;[exact HN|split;[eapply binary_first;exact HE|exact tt]].
  - eapply transport;[|exact HU];split;[exact HN|split;[eapply binary_second;exact HE|exact tt]].
Defined.
Definition extension_view G op W R d T h n E u (HM:derives G (model op W R d T h))
  (HF:derives G (fact T h n (binary GExtend E u))) : derives G (result op R d T h n E u).
Proof. eapply cases;[|exact HM|exact HF].
  split;[eapply empty_case|split;[apply extension_case|exact tt]]. Defined.
End ArithmeticEnvironmentInvariantViews.
Print Assumptions ArithmeticEnvironmentInvariantViews.extension_view.
