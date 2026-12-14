(** Construct a binder lift with its query/local bounds derived from the
    source-dependent context envelope. Original Code guards remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticContextInsertionBounds ArithmeticContextInsertionCarrier ArithmeticOffsetContextParameters ArithmeticOffsetContextData ArithmeticOffsetContextSyntax ArithmeticOffsetContextRules ArithmeticOffsetContextSetup ArithmeticOffsetContextInvariantSyntax ArithmeticOffsetContextInvariant ArithmeticOffsetContextBounds.
Module ArithmeticOffsetContextConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters ArithmeticOffsetContextData.ArithmeticOffsetContextData ArithmeticOffsetContextSyntax.ArithmeticOffsetContextSyntax ArithmeticOffsetContextRules.ArithmeticOffsetContextRules ArithmeticOffsetContextSetup.ArithmeticOffsetContextSetup ArithmeticOffsetContextInvariantSyntax.ArithmeticOffsetContextInvariantSyntax ArithmeticOffsetContextInvariant.ArithmeticOffsetContextInvariant.
Definition room P:=Le (ArithmeticContextInsertionBounds.limit (seed P)) (context_bound P).
Definition source_context_bound G P (HC:derives G (room P)) : derives G (Le (src_bound P) (context_bound P)).
Proof. eapply transitive;[apply extend_right|].
 eapply transitive;[apply ArithmeticContextInsertionCarrier.source_bound|exact HC]. Defined.
Definition head G P n D k E (HC:derives G (room P))
 (HS:derives G (scoped P n D)) (HK:derives G (Le k n)) (HE:derives G (enclosed P D E)) :
 derives G (Le (query n D k E) (context_bound P)).
Proof.
 eapply transitive;[eapply ArithmeticContextInsertionBounds.head_bound|exact HC].
 - eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D] 0 HS)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D] 1 HS)|apply extend_right].
 - eapply transitive;[exact HK|eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D] 0 HS)|apply extend_right]].
 - exact HE.
Defined.
Definition base G P I n D E (HM:derives G (model P I (Succ (context_bound P))))
 (HC:derives G (room P)) (HS:derives G (scoped P n D))
 (HW:derives G (wf P (Add n (amount P)) E))
 (HL:derives G (mapped P D E Zero)) (HE:derives G (code P E)) (HX:derives G (enclosed P D E)) :
 derives G (insertion I (Succ (context_bound P)) n D Zero E).
Proof.
 pose proof (head G P n D Zero E HC HS (zero G n) HX) as HQ.
 eapply ArithmeticOffsetContextRules.base;[exact HM| | | |exact HW|exact HL|exact HE|exact HX|apply successor_monotone;exact HQ].
 - eapply transitive;[exact (call_field G Context [n;D;Zero;E] 0)|exact HQ].
 - eapply transitive;[exact (call_field G Context [n;D;Zero;E] 1)|exact HQ].
 - eapply transitive;[exact (call_field G Context [n;D;Zero;E] 3)|exact HQ].
Defined.
Definition lift G P I n D k E A B (HM:derives G (model P I (Succ (context_bound P))))
 (HC:derives G (conditions P)) (HR:derives G (room P))
 (HI:derives G (insertion I (Succ (context_bound P)) n D k E))
 (HS:derives G (scoped P (Succ n) (binary GExtend D A)))
 (HO:derives G (offset P k A B)) (HB:derives G (code P B)) (HE:derives G (code P (binary GExtend E B))) :
 derives G (insertion I (Succ (context_bound P)) (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B)).
Proof.
 pose proof (valid G P I n D k E HM HC HI) as HV.
 pose proof (and_left _ _ _ HV) as HK.
 pose proof (ArithmeticOffsetContextBounds.lifted G P n D k E A B HC HK HS HO
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HV)))) as HX.
 pose proof (head G P (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B)
 HR HS (successor_monotone _ _ _ HK) HX) as HQ.
 eapply ArithmeticOffsetContextRules.lift;[exact HM| | | | | | |exact HI| |apply successor_monotone;exact HQ].
 - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 0 HI).
 - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 1 HI).
 - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 2 HI).
 - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI).
 - eapply transitive;[apply forget_successor,second_bound|].
   eapply transitive;[apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 1 HS)|exact (source_context_bound G P HR)].
 - eapply transitive;[apply forget_successor,second_bound|].
   eapply transitive;[exact (call_field G Context [Succ n;binary GExtend D A;Succ k;binary GExtend E B] 3)|exact HQ].
 - apply and_intro;[exact HO|apply and_intro;[exact HS|apply and_intro;assumption]].
Defined.
End ArithmeticOffsetContextConstructors.
Print Assumptions ArithmeticOffsetContextConstructors.base.
Print Assumptions ArithmeticOffsetContextConstructors.lift.
