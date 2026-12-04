(** Actual bounded construction of empty and extended invariant lists. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticBinaryConstructors
  ArithmeticClauseFormula ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticEnvironmentInvariantProgram.
Module ArithmeticEnvironmentInvariantConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticEnvironmentInvariantProgram.ArithmeticEnvironmentInvariantProgram.
Lemma extension_size op : local_count (body (extension_rule op))=3.
Proof. destruct op;reflexivity. Qed.
Definition empty G op W R d T n (HM:derives G (model op W R d T (Succ W)))
  (HB:derives G (Le (query n (atom GEmpty)) W)) : derives G (fact T (Succ W) n (atom GEmpty)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G (program op) empty_rule 0 W R d T (Succ W) (fun _=>n));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
  intros [|z] Hz;try (cbn in Hz;exfalso;lia).
  eapply transitive;[exact (call_field G Context [n;atom GEmpty] 0)|exact HB].
Defined.
Definition extension G op W R d T n E u (HM:derives G (model op W R d T (Succ W)))
  (HP:derives G (fact T (Succ W) n E))
  (HU:derives G (ArithmeticCheckerFacts.fact R d op [n;u]))
  (HB:derives G (Le (query n (binary GExtend E u)) W)) : derives G (fact T (Succ W) n (binary GExtend E u)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G (program op) (extension_rule op) 1 W R d T (Succ W)
    (fun z=>match z with 0=>n|1=>E|_=>u end));
    [reflexivity|exact HM| |rewrite extension_size;apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact HB].
  - intros [|[|[|z]]] Hz;rewrite extension_size in Hz;try (exfalso;lia).
    + eapply transitive;[exact (call_field G Context [n;binary GExtend E u] 0)|exact HB].
    + eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G Context [n;binary GExtend E u] 1)|exact HB].
    + eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[exact (call_field G Context [n;binary GExtend E u] 1)|exact HB].
  - rewrite extension_size;change (derives G (And (inst (query n E) (predicate T (Succ W))) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
  - rewrite extension_size.
    change (derives G (And (inst
      (subst_term (assign 3 (fun z=>match z with 0=>n|1=>E|_=>u end)) (invoke op [Var 0;Var 2]))
      (predicate R d)) (Eq Zero Zero))).
    rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.invoke_subst;cbn [List.map subst_term assign].
    change (derives G (And (inst (invoke op [n;u]) (predicate R d)) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;[exact HU|apply eq_reflexivity].
Defined.
End ArithmeticEnvironmentInvariantConstructors.
Print Assumptions ArithmeticEnvironmentInvariantConstructors.empty.
Print Assumptions ArithmeticEnvironmentInvariantConstructors.extension.
