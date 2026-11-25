(** Ordered original Shift commutes with any bounded direct offset.
    Every offset depth uses the same syntax and shift models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallBounds ArithmeticModelCarrier ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCarrier ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax ArithmeticShiftTotality ArithmeticShiftCommutation ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftSquareSyntax.
Module ArithmeticOffsetShiftSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCallBounds.ArithmeticCallBounds ArithmeticModelCarrier.ArithmeticModelCarrier ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCarrier.ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftSquareSyntax.ArithmeticOffsetShiftSquareSyntax.
Definition zero_value G P j k t s u v (HM:derives G (conditions P))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Shift [j;t;s]))
 (HU:derives G (offset P k Zero t u)) (HV:derives G (offset P (Succ k) Zero s v)) :
 derives G (output P j u v).
Proof.
 assert (HF:derives G (output P j t s)).
 { exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Shift [j;t;s]
   (transitive G _ _ _ (source_to_raw G P HM) (raw_to_shift G P HM))
   (source_model G P HM) (shift_model G P HM) HS). }
 eapply ArithmeticFactTransport.transport;[|exact HF].
 split;[apply eq_reflexivity|split;[|split;[|exact tt]]];apply symmetry;
 [exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P) k t u (coherence_conditions G P HM) HU)
 |exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P) (Succ k) s v (coherence_conditions G P HM) HV)].
Defined.
Definition advance G P n j k d t s u v u1 v1
 (HM:derives G (conditions P)) (HD:derives G (Le (Succ d) (source_bound P)))
 (HJ:derives G (Le j k)) (HK:derives G (Le k n))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (HP:derives G (output P j u v))
 (HU:derives G (offset P k d t u)) (HV:derives G (offset P (Succ k) d s v))
 (HU1:derives G (offset P k (Succ d) t u1)) (HV1:derives G (offset P (Succ k) (Succ d) s v1)) :
 derives G (output P j u1 v1).
Proof.
 pose proof (offset_scope G P n k (Succ d) t u1 HM HD HK ST HU1) as SU1.
 pose proof (scope_fact G P Scope [Add n (Succ d);u1] HM SU1) as SS.
 assert (JD:derives G (Le j (Add n (Succ d)))).
 { eapply transitive;[exact HJ|eapply transitive;[exact HK|apply extend_right]]. }
 pose proof (shift_fact G P Shift [k;u;u1] HM
  (ArithmeticOffsetShiftCoherence.adjacent G (coherence P) k d t u u1 (coherence_conditions G P HM) HU HU1)) as H1.
 pose proof (shift_fact G P Shift [Succ k;v;v1] HM
  (ArithmeticOffsetShiftCoherence.adjacent G (coherence P) (Succ k) d s v v1 (coherence_conditions G P HM) HV HV1)) as H4.
 pose proof (renaming _ _ S (shift_model G P HM)) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HJ) as PJ.
 pose proof (renaming _ _ S H1) as P1;rewrite fact_rename in P1;cbn [map rename_term] in P1.
 pose proof (renaming _ _ S H4) as P4;rewrite fact_rename in P4;cbn [map rename_term] in P4.
 pose proof (renaming _ _ S HP) as PP;rewrite output_rename in PP.
 eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G (scope_bound P) (scope_table P)
  (shift_bound P) (shift_table P) (Add n (Succ d)) j u1
  (scope_model G P HM) (shift_model G P HM) (shift_capacity G P HM) JD SS)|].
 unfold shift_formula;rewrite output_rename.
 match goal with |-derives ?C _=>assert (H2:derives C (output (rename_parameters S P) (shift_term j) (shift_term u1) (Var 0)))
 by (eapply and_right;eapply and_right;apply here) end.
 eapply ArithmeticFactTransport.transport;[|exact H2].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 eapply ArithmeticShiftCommutation.shift_commute;
 [relax PM|relax PJ|relax P1|exact H2|relax PP|relax P4].
Defined.
Definition zero_range G P j k t s (HM:derives G (conditions P))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Shift [j;t;s])) :
 derives G (range P j k t s Zero).
Proof.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply zero_value;[relax PHM|relax PHS|apply under,here|apply here].
Defined.
Definition successor_from_first G P n j k d t s u u1 v1
 (HM:derives G (conditions P)) (HD:derives G (Le (Succ d) (source_bound P)))
 (HJ:derives G (Le j k)) (HK:derives G (Le k n))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;s]))
 (HP:derives G (range P j k t s d)) (HU:derives G (offset P k d t u))
 (HU1:derives G (offset P k (Succ d) t u1)) (HV1:derives G (offset P (Succ k) (Succ d) s v1)) :
 derives G (output P j u1 v1).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S HD) as PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ S HJ) as PHJ;cbn [map rename_term] in PHJ.
 pose proof (renaming _ _ S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ S HP) as PHP;rewrite range_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (renaming _ _ S HU) as PHU;rewrite offset_rename in PHU;cbn [map rename_term] in PHU.
 pose proof (renaming _ _ S HU1) as PHU1;rewrite offset_rename in PHU1;cbn [map rename_term] in PHU1.
 pose proof (renaming _ _ S HV1) as PHV1;rewrite offset_rename in PHV1;cbn [map rename_term] in PHV1.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G P (Succ n) (Succ k) d s
  HM (forget_successor G d (source_bound P) HD) (successor_monotone G k n HK) SS)|].
 unfold shift_formula;rewrite output_rename.
 match goal with |-derives ?C _=>assert (HV:derives C
  (offset (rename_parameters S P) (Succ (shift_term k)) (shift_term d) (shift_term s) (Var 0)))
 by (eapply and_right;apply here) end.
 eapply (advance _ (rename_parameters S P));
 [relax PHM|relax PHD|relax PHJ|relax PHK|relax PST| |relax PHU|exact HV|relax PHU1|relax PHV1].
 eapply use_range;[relax PHP|relax PHU|exact HV].
Defined.
Definition successor_point G P n j k d t s u1 v1
 (HM:derives G (conditions P)) (HD:derives G (Le (Succ d) (source_bound P)))
 (HJ:derives G (Le j k)) (HK:derives G (Le k n))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;s]))
 (HP:derives G (range P j k t s d))
 (HU1:derives G (offset P k (Succ d) t u1)) (HV1:derives G (offset P (Succ k) (Succ d) s v1)) :
 derives G (output P j u1 v1).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S HD) as PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ S HJ) as PHJ;cbn [map rename_term] in PHJ.
 pose proof (renaming _ _ S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ S SS) as PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 pose proof (renaming _ _ S HP) as PHP;rewrite range_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (renaming _ _ S HU1) as PHU1;rewrite offset_rename in PHU1;cbn [map rename_term] in PHU1.
 pose proof (renaming _ _ S HV1) as PHV1;rewrite offset_rename in PHV1;cbn [map rename_term] in PHV1.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G P n k d t
  HM (forget_successor G d (source_bound P) HD) HK ST)|].
 unfold shift_formula;rewrite output_rename.
 eapply (successor_from_first _ (rename_parameters S P));
 [relax PHM|relax PHD|relax PHJ|relax PHK|relax PST|relax PSS|relax PHP|
  eapply and_right;apply here|relax PHU1|relax PHV1].
Defined.
Definition successor_range G P n j k d t s
 (HM:derives G (conditions P)) (HD:derives G (Le (Succ d) (source_bound P)))
 (HJ:derives G (Le j k)) (HK:derives G (Le k n))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;s]))
 (HP:derives G (range P j k t s d)) : derives G (range P j k t s (Succ d)).
Proof.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 2 (offset_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [map rename_term] in PHD.
 pose proof (push 2 (offset_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [map rename_term] in PHK.
 pose proof (push 2 (offset_bound P) G _ ST) as PST;unfold raise in PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (push 2 (offset_bound P) G _ SS) as PSS;unfold raise in PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 pose proof (push 2 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite range_rename in PHP;cbn [map rename_term] in PHP.
 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply successor_point;
 [relax PHM|relax PHD|relax PHJ|relax PHK|relax PST|relax PSS|relax PHP|apply under,here|apply here].
Defined.
Definition all_commute G P n j k t s
 (HM:derives G (conditions P)) (HJ:derives G (Le j k)) (HK:derives G (Le k n))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;s]))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Shift [j;t;s])) :
 derives G (All (property P j k t s)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;apply imp_intro;eapply zero_range;[relax HM|relax HS]|].
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S HJ) as PHJ;cbn [map rename_term] in PHJ.
 pose proof (renaming _ _ S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ S SS) as PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor_range;[relax PHM|apply here|relax PHJ|relax PHK|relax PST|relax PSS|].
 eapply imp_elim;[apply under,here|apply forget_successor,here].
Defined.
Definition shift_transport G P n j k d t s u v
 (HM:derives G (conditions P)) (HJ:derives G (Le j k)) (HK:derives G (Le k n))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;s]))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Shift [j;t;s]))
 (HD:derives G (Le d (source_bound P)))
 (HU:derives G (offset P k d t u)) (HV:derives G (offset P (Succ k) d s v)) :
 derives G (output P j u v).
Proof.
 pose proof (all_elim G _ d (all_commute G P n j k t s HM HJ HK ST SS HS)) as H;
 rewrite property_inst in H;exact (use_range G P j k t s d u v (imp_elim _ _ _ H HD) HU HV).
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (conditions (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8))) (Imp (Le (Var 6) (Var 5)) (Imp (Le (Var 5) (Var 7)) (Imp (fact (source_table (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8))) (Succ (source_bound (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)))) Scope [(Var 7);(Var 3)]) (Imp (fact (source_table (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8))) (Succ (source_bound (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)))) Scope [Succ (Var 7);(Var 2)]) (Imp (fact (source_table (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8))) (Succ (source_bound (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)))) Shift [(Var 6);(Var 3);(Var 2)]) (Imp (Le (Var 4) (source_bound (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)))) (Imp (offset (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)) (Var 5) (Var 4) (Var 3) (Var 1)) (Imp (offset (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)) (Succ (Var 5)) (Var 4) (Var 2) (Var 0)) (output (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)) (Var 6) (Var 1) (Var 0))))))))))))))))))))))))))))))))))))))))).
Proof. do 30 apply all_intro;do 9 apply imp_intro;
 eapply (shift_transport _ (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25)) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8)) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticOffsetShiftSquare.
Print Assumptions ArithmeticOffsetShiftSquare.all_commute.
Print Assumptions ArithmeticOffsetShiftSquare.shift_transport.
Print Assumptions ArithmeticOffsetShiftSquare.universal.
