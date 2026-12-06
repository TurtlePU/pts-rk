(** Eliminate both original Code guards of the direct-offset binder
    constructor. The declaration scope and context serialization are built
    in fixed models; no target Wf or Typing premise is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSerializationBounds ArithmeticScopeSerialization ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetLookupOperations ArithmeticOffsetContextParameters ArithmeticOffsetContextData ArithmeticOffsetContextSyntax ArithmeticOffsetContextSetup ArithmeticOffsetContextInvariantSyntax ArithmeticOffsetContextInvariant ArithmeticOffsetContextBounds ArithmeticOffsetContextConstructors ArithmeticCodeClosure.
Module ArithmeticOffsetContextCoding.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters ArithmeticOffsetContextData.ArithmeticOffsetContextData ArithmeticOffsetContextSyntax.ArithmeticOffsetContextSyntax ArithmeticOffsetContextSetup.ArithmeticOffsetContextSetup ArithmeticOffsetContextInvariantSyntax.ArithmeticOffsetContextInvariantSyntax ArithmeticOffsetContextInvariant.ArithmeticOffsetContextInvariant ArithmeticOffsetContextBounds.ArithmeticOffsetContextBounds.
Definition capacities P:=And
 (Le (ArithmeticSerializationBounds.limit (ArithmeticOffsetSubstitutionSetup.raw_source_bound (substitutions P))) (out_bound P))
 (Le (ArithmeticSerializationBounds.limit (context_bound P)) (out_bound P)).
Lemma capacities_rename P f : rename_formula f (capacities P)=capacities (rename_parameters f P).
Proof. unfold capacities;cbn [rename_formula];rewrite !ArithmeticSerializationBounds.limit_rename;reflexivity. Qed.
Definition target G P (HC:derives G (conditions P)) :
 derives G (ArithmeticCheckerFacts.model (out_bound P) (out_original P) (Succ (out_bound P))).
Proof. eapply ArithmeticOffsetLookupOperations.target_model;exact (lookup_ready G P HC). Defined.
Definition declaration_code G P n D k A B (HC:derives G (conditions P))
 (CS:derives G (capacities P)) (HK:derives G (Le k n))
 (HS:derives G (scoped P (Succ n) (ArithmeticCheckerProgram.binary GExtend D A)))
 (HO:derives G (offset P k A B)) : derives G (code P B).
Proof.
 pose proof (substitutions_ready G P HC) as MS.
 eapply ArithmeticScopeSerialization.scope_code;
 [exact (ArithmeticOffsetSubstitutionSetup.raw_source_model G (substitutions P) MS)|exact (target G P HC)|
  eapply and_left;exact CS|].
 exact (ArithmeticOffsetSubstitutionCarrier.offset_scope G (substitutions P) n k (amount P) A B
 MS (amount_bound G P HC) HK (declaration G P n D A HC HS) HO).
Defined.
Definition lift G P I n D k E A B (HM:derives G (model P I (Succ (context_bound P))))
 (HC:derives G (conditions P)) (HR:derives G (ArithmeticOffsetContextConstructors.room P))
 (CS:derives G (capacities P))
 (HI:derives G (insertion I (Succ (context_bound P)) n D k E))
 (HS:derives G (scoped P (Succ n) (ArithmeticCheckerProgram.binary GExtend D A)))
 (HO:derives G (offset P k A B)) :
 derives G (insertion I (Succ (context_bound P)) (Succ n) (ArithmeticCheckerProgram.binary GExtend D A)
 (Succ k) (ArithmeticCheckerProgram.binary GExtend E B)).
Proof.
 pose proof (valid G P I n D k E HM HC HI) as HV.
 pose proof (and_left _ _ _ HV) as HK.
 pose proof (declaration_code G P n D k A B HC CS HK HS HO) as CB.
 pose proof (ArithmeticOffsetContextBounds.lifted G P n D k E A B HC HK HS HO
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HV)))) as HX.
 pose proof (ArithmeticOffsetContextConstructors.head G P (Succ n) (ArithmeticCheckerProgram.binary GExtend D A)
 (Succ k) (ArithmeticCheckerProgram.binary GExtend E B) HR HS (ArithmeticSuccessorDeductions.successor_monotone _ _ _ HK) HX) as HQ.
 eapply ArithmeticOffsetContextConstructors.lift;[exact HM|exact HC|exact HR|exact HI|exact HS|exact HO|exact CB|].
 eapply ArithmeticCodeClosure.extension;[exact (target G P HC)|eapply and_left;eapply and_right;exact HV|exact CB|].
 eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone|eapply and_right;exact CS].
 eapply transitive;[exact (call_field G Context [Succ n;ArithmeticCheckerProgram.binary GExtend D A;Succ k;ArithmeticCheckerProgram.binary GExtend E B] 3)|exact HQ].
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (model (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7)) (Var 6) (Succ (context_bound (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7))))) (Imp (conditions (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7))) (Imp (ArithmeticOffsetContextConstructors.room (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7))) (Imp (capacities (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7))) (Imp (insertion (Var 6) (Succ (context_bound (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7)))) (Var 5) (Var 4) (Var 3) (Var 2)) (Imp (scoped (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7)) (Succ (Var 5)) (ArithmeticCheckerProgram.binary GExtend (Var 4) (Var 1))) (Imp (offset (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7)) (Var 3) (Var 1) (Var 0)) (insertion (Var 6) (Succ (context_bound (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7)))) (Succ (Var 5)) (ArithmeticCheckerProgram.binary GExtend (Var 4) (Var 1)) (Succ (Var 3)) (ArithmeticCheckerProgram.binary GExtend (Var 2) (Var 0))))))))))))))))))))))))))))))))))))))))))))))).
Proof. do 37 apply all_intro;do 7 apply imp_intro;eapply (lift _ (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 36) (Var 35) (Var 34) (Var 33) (Var 32)) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7)) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition serialization_budget C V:=Add (ArithmeticSerializationBounds.limit C) (ArithmeticSerializationBounds.limit V).
Lemma budget_subst C V f : subst_term f (serialization_budget C V)=serialization_budget (subst_term f C) (subst_term f V).
Proof. unfold serialization_budget;cbn [subst_term];rewrite !ArithmeticSerializationBounds.limit_subst;reflexivity. Qed.
Definition serialization_height:=ArithmeticTermTowerBounds.height (serialization_budget (Var 0) (Var 1)).
Definition budget_bound G C V X (HC:derives G (Le C X)) (HV:derives G (Le V X)) :
 derives G (Le (serialization_budget C V) (ArithmeticTermTowerBounds.iterate serialization_height X)).
Proof.
 pose (f:=fun z=>match z with 0=>C|_=>V end).
 assert (HF:forall z,derives G (Le (f z) X)) by (intros [|z];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (serialization_budget (Var 0) (Var 1)) G f X HF) as H.
 rewrite budget_subst in H;exact H.
Defined.
Definition from_budget G P (HB:derives G (Le (serialization_budget
 (ArithmeticOffsetSubstitutionSetup.raw_source_bound (substitutions P)) (context_bound P)) (out_bound P))) :
 derives G (capacities P).
Proof. apply and_intro;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact HB|
 apply ArithmeticDigitBounds.extend_left|exact HB]. Defined.
End ArithmeticOffsetContextCoding.
Print Assumptions ArithmeticOffsetContextCoding.declaration_code.
Print Assumptions ArithmeticOffsetContextCoding.lift.
Print Assumptions ArithmeticOffsetContextCoding.universal.
Print Assumptions ArithmeticOffsetContextCoding.budget_bound.
