(** The two actual alignment constructors share the map's finite least table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticClauseFormula
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentAlignmentProgram.
Module ArithmeticEnvironmentAlignmentConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticEnvironmentAlignmentProgram.ArithmeticEnvironmentAlignmentProgram.
Definition base G V R d T k E F v (HM:derives G (model V R d T (Succ V)))
 (HP:derives G (ArithmeticEnvironmentMapProgram.fact T (Succ V) k E F))
 (HB:derives G (Le (query Zero k E (binary GExtend F v)) V)) : derives G (fact T (Succ V) Zero k E (binary GExtend F v)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G ArithmeticEnvironmentMapProgram.program base_rule 2 V R d T (Succ V)
  (fun z=>match z with 0=>k|1=>E|2=>F|_=>v end));
  [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
   + eapply transitive;[exact (call_field G Lookup [Zero;k;E;binary GExtend F v] 1)|exact HB].
   + eapply transitive;[exact (call_field G Lookup [Zero;k;E;binary GExtend F v] 2)|exact HB].
   + eapply transitive;[apply forget_successor,first_bound|];eapply transitive;[exact (call_field G Lookup [Zero;k;E;binary GExtend F v] 3)|exact HB].
   + eapply transitive;[apply forget_successor,second_bound|];eapply transitive;[exact (call_field G Lookup [Zero;k;E;binary GExtend F v] 3)|exact HB].
 - change (derives G (And (inst (ArithmeticEnvironmentMapProgram.query k E F) (predicate T (Succ V))) (Eq Zero Zero)));
    rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
Defined.
Definition step G V R d T j k E F a b (HM:derives G (model V R d T (Succ V)))
 (HP:derives G (fact T (Succ V) j k E F)) (HS:derives G (ArithmeticCheckerFacts.fact R d Shift [k;a;b]))
 (HB:derives G (Le (query (Succ j) k (binary GExtend E a) (binary GExtend F b)) V)) :
 derives G (fact T (Succ V) (Succ j) k (binary GExtend E a) (binary GExtend F b)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G ArithmeticEnvironmentMapProgram.program step_rule 3 V R d T (Succ V)
  (fun z=>match z with 0=>j|1=>k|2=>E|3=>F|4=>a|_=>b end));
  [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact HB].
 - intros [|[|[|[|[|[|z]]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + eapply transitive;[apply forget_successor;exact (call_field G Lookup [Succ j;k;binary GExtend E a;binary GExtend F b] 0)|exact HB].
   + eapply transitive;[exact (call_field G Lookup [Succ j;k;binary GExtend E a;binary GExtend F b] 1)|exact HB].
   + eapply transitive;[apply forget_successor,first_bound|];eapply transitive;[exact (call_field G Lookup [Succ j;k;binary GExtend E a;binary GExtend F b] 2)|exact HB].
   + eapply transitive;[apply forget_successor,first_bound|];eapply transitive;[exact (call_field G Lookup [Succ j;k;binary GExtend E a;binary GExtend F b] 3)|exact HB].
   + eapply transitive;[apply forget_successor,second_bound|];eapply transitive;[exact (call_field G Lookup [Succ j;k;binary GExtend E a;binary GExtend F b] 2)|exact HB].
   + eapply transitive;[apply forget_successor,second_bound|];eapply transitive;[exact (call_field G Lookup [Succ j;k;binary GExtend E a;binary GExtend F b] 3)|exact HB].
 - change (derives G (And (inst (query j k E F) (predicate T (Succ V))) (Eq Zero Zero)));
    rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
 - change (derives G (And (inst (invoke Shift [k;a;b]) (predicate R d)) (Eq Zero Zero)));
    rewrite predicate_inst;apply and_intro;[exact HS|apply eq_reflexivity].
Defined.
End ArithmeticEnvironmentAlignmentConstructors.
Print Assumptions ArithmeticEnvironmentAlignmentConstructors.base.
Print Assumptions ArithmeticEnvironmentAlignmentConstructors.step.
