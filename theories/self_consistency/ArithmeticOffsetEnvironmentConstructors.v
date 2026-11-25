(** The four literal constructors of the joint offset-map and append graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticBinaryConstructors
  ArithmeticClauseFormula ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticOffsetEnvironmentProgram.
Module ArithmeticOffsetEnvironmentConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticOffsetEnvironmentProgram.ArithmeticOffsetEnvironmentProgram.
Definition empty G W R d T k (HM:derives G (model W R d T (Succ W)))
  (HB:derives G (Le (query k (atom GEmpty) (atom GEmpty)) W)) : derives G (fact T (Succ W) k (atom GEmpty) (atom GEmpty)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G program empty_rule 0 W R d T (Succ W) (fun _=>k));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
  intros [|z] Hz;try (cbn in Hz;exfalso;lia).
  eapply transitive;[exact (call_field G Context [k;atom GEmpty;atom GEmpty] 0)|exact HB].
Defined.
Definition extension G W R d T k E F a b (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (fact T (Succ W) k E F))
  (HS:derives G (ArithmeticCheckerFacts.fact R d Shift [Zero;k;a;b]))
  (HB:derives G (Le (query k (binary GExtend E a) (binary GExtend F b)) W)) :
  derives G (fact T (Succ W) k (binary GExtend E a) (binary GExtend F b)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G program extension_rule 1 W R d T (Succ W)
    (fun z=>match z with 0=>k|1=>E|2=>F|3=>a|_=>b end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact HB].
  - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[exact (call_field G Context [k;binary GExtend E a;binary GExtend F b] 0)|exact HB].
    + eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G Context [k;binary GExtend E a;binary GExtend F b] 1)|exact HB].
    + eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G Context [k;binary GExtend E a;binary GExtend F b] 2)|exact HB].
    + eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[exact (call_field G Context [k;binary GExtend E a;binary GExtend F b] 1)|exact HB].
    + eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[exact (call_field G Context [k;binary GExtend E a;binary GExtend F b] 2)|exact HB].
  - change (derives G (And (inst (query k E F) (predicate T (Succ W))) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
  - change (derives G (And (inst (invoke Shift [Zero;k;a;b]) (predicate R d)) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;[exact HS|apply eq_reflexivity].
Defined.
Definition append_empty G W R d T E (HM:derives G (model W R d T (Succ W)))
 (HB:derives G (Le (append_query E (atom GEmpty) E) W)) : derives G (appended T (Succ W) E (atom GEmpty) E).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program append_base 2 W R d T (Succ W) (fun _=>E));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
 intros [|z] Hz;try (cbn in Hz;exfalso;lia).
 eapply transitive;[exact (call_field G Lookup [E;atom GEmpty;E] 0)|exact HB].
Defined.
Definition append_extension G W R d T E I F a (HM:derives G (model W R d T (Succ W)))
 (HP:derives G (appended T (Succ W) E I F))
 (HB:derives G (Le (append_query E (binary GExtend I a) (binary GExtend F a)) W)) :
 derives G (appended T (Succ W) E (binary GExtend I a) (binary GExtend F a)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program append_step 3 W R d T (Succ W)
  (fun z=>match z with 0=>E|1=>I|2=>F|_=>a end));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
   + eapply transitive;[exact (call_field G Lookup [E;binary GExtend I a;binary GExtend F a] 0)|exact HB].
   + eapply transitive;[apply forget_successor,first_bound|].
     eapply transitive;[exact (call_field G Lookup [E;binary GExtend I a;binary GExtend F a] 1)|exact HB].
   + eapply transitive;[apply forget_successor,first_bound|].
     eapply transitive;[exact (call_field G Lookup [E;binary GExtend I a;binary GExtend F a] 2)|exact HB].
   + eapply transitive;[apply forget_successor,second_bound|].
     eapply transitive;[exact (call_field G Lookup [E;binary GExtend I a;binary GExtend F a] 1)|exact HB].
 - change (derives G (And (inst (append_query E I F) (predicate T (Succ W))) (Eq Zero Zero)));
     rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
Defined.
End ArithmeticOffsetEnvironmentConstructors.
Print Assumptions ArithmeticOffsetEnvironmentConstructors.empty.
Print Assumptions ArithmeticOffsetEnvironmentConstructors.extension.
Print Assumptions ArithmeticOffsetEnvironmentConstructors.append_empty.
Print Assumptions ArithmeticOffsetEnvironmentConstructors.append_extension.
