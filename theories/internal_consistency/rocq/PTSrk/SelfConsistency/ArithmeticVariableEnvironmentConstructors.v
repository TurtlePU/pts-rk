(** The actual two constructors of consecutive-variable lists. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticPairDeductions
  ArithmeticClauseFormula ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticVariableEnvironmentProgram.
Module ArithmeticVariableEnvironmentConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticVariableEnvironmentProgram.ArithmeticVariableEnvironmentProgram.
Definition empty G W R d T i (HM:derives G (model W R d T (Succ W)))
  (HB:derives G (Le (query i (atom GEmpty)) W)) : derives G (fact T (Succ W) i (atom GEmpty)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G program empty_rule 0 W R d T (Succ W) (fun _=>i));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
  intros [|z] Hz;try (cbn in Hz;exfalso;lia).
  eapply transitive;[exact (call_field G Context [i;atom GEmpty] 0)|exact HB].
Defined.
Definition extension G W R d T i E a (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (fact T (Succ W) (Succ i) E))
  (HN:derives G (ArithmeticCheckerFacts.fact R d Natural [a;i]))
  (HB:derives G (Le (query i (binary GExtend E (unary TVar a))) W)) :
  derives G (fact T (Succ W) i (binary GExtend E (unary TVar a))).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G program extension_rule 1 W R d T (Succ W)
    (fun z=>match z with 0=>i|1=>E|_=>a end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact HB].
  - intros [|[|[|z]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[exact (call_field G Context [i;binary GExtend E (unary TVar a)] 0)|exact HB].
    + eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G Context [i;binary GExtend E (unary TVar a)] 1)|exact HB].
    + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
      eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[exact (call_field G Context [i;binary GExtend E (unary TVar a)] 1)|exact HB].
  - change (derives G (And (inst (query (Succ i) E) (predicate T (Succ W))) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
  - change (derives G (And (inst (invoke Natural [a;i]) (predicate R d)) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;[exact HN|apply eq_reflexivity].
Defined.
End ArithmeticVariableEnvironmentConstructors.
Print Assumptions ArithmeticVariableEnvironmentConstructors.empty.
Print Assumptions ArithmeticVariableEnvironmentConstructors.extension.
