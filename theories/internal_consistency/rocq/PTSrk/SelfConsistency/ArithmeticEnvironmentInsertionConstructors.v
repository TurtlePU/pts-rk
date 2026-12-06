(** Both literal insertion constructors, with local bounds derived from
    the produced head. No insertion, operation or semantic oracle is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticHornInstanceSyntax
  ArithmeticLocalAssignments ArithmeticEnvironmentInsertionProgram.
Module ArithmeticEnvironmentInsertionConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticEnvironmentInsertionProgram.ArithmeticEnvironmentInsertionProgram.
Definition base G W T E u (HM:derives G (model W T (Succ W)))
  (HB:derives G (Le (query Zero E (binary GExtend E u)) W)) : derives G (fact T (Succ W) Zero E (binary GExtend E u)).
Proof.
  eapply (instance G base_clause 0 W T (Succ W) (fun z=>match z with 0=>E|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
  intros [|[|z]] Hz;try (cbn in Hz;exfalso;lia).
  - eapply transitive;[exact (call_field G Context [Zero;E;binary GExtend E u] 1)|exact HB].
  - eapply transitive;[apply forget_successor,second_bound|].
    eapply transitive;[exact (call_field G Context [Zero;E;binary GExtend E u] 2)|exact HB].
Defined.
Definition step G W T k E F u (HM:derives G (model W T (Succ W)))
  (HP:derives G (fact T (Succ W) k E F))
  (HB:derives G (Le (query (Succ k) (binary GExtend E u) (binary GExtend F u)) W)) :
  derives G (fact T (Succ W) (Succ k) (binary GExtend E u) (binary GExtend F u)).
Proof.
  eapply (instance G step_clause 1 W T (Succ W) (fun z=>match z with 0=>k|1=>E|2=>F|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply successor_monotone;exact HB].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply forget_successor;exact (call_field G Context [Succ k;binary GExtend E u;binary GExtend F u] 0)|exact HB].
    + eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G Context [Succ k;binary GExtend E u;binary GExtend F u] 1)|exact HB].
    + eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G Context [Succ k;binary GExtend E u;binary GExtend F u] 2)|exact HB].
    + eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[exact (call_field G Context [Succ k;binary GExtend E u;binary GExtend F u] 1)|exact HB].
  - change (derives G (And (inst (query k E F) (predicate T (Succ W))) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
Defined.
End ArithmeticEnvironmentInsertionConstructors.
Print Assumptions ArithmeticEnvironmentInsertionConstructors.base.
Print Assumptions ArithmeticEnvironmentInsertionConstructors.step.
