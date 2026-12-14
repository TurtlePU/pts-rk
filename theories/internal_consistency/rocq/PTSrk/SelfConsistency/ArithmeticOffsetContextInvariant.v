(** One bounded induction derives cutoff validity, target Code and the actual original lookup map for every accepted context relation row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticContextInsertionBounds ArithmeticOffsetLookupExtension ArithmeticOffsetLookupBudget ArithmeticFiniteSetActions ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetContextParameters ArithmeticOffsetContextData ArithmeticOffsetContextSyntax ArithmeticOffsetContextRules ArithmeticOffsetContextViews ArithmeticOffsetContextSetup ArithmeticOffsetContextInvariantSyntax ArithmeticOffsetContextBounds.
Module ArithmeticOffsetContextInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters ArithmeticOffsetContextData.ArithmeticOffsetContextData ArithmeticOffsetContextSyntax.ArithmeticOffsetContextSyntax ArithmeticOffsetContextRules.ArithmeticOffsetContextRules ArithmeticOffsetContextViews.ArithmeticOffsetContextViews ArithmeticOffsetContextSetup.ArithmeticOffsetContextSetup ArithmeticOffsetContextInvariantSyntax.ArithmeticOffsetContextInvariantSyntax.
Definition lift_result G P n D k E A B (HC:derives G (conditions P))
 (HP:derives G (result P D n k E)) (HG:derives G (guards P n D k E A B))
 (HE:derives G (Le E (context_bound P))) (HB:derives G (Le B (context_bound P))) :
 derives G (result P (binary GExtend D A) (Succ n) (Succ k) (binary GExtend E B)).
Proof.
 apply and_intro;[apply successor_monotone;eapply and_left;exact HP|].
 apply and_intro;[eapply and_right;eapply and_right;eapply and_right;exact HG|].
 apply and_intro.
 - eapply ArithmeticOffsetLookupExtension.from_context;
   [exact (lookup_ready G P HC)|eapply and_left;exact HP|exact (amount_bound G P HC)|
    eapply and_left;eapply and_right;exact HG|eapply and_left;exact HG|
    eapply and_left;eapply and_right;eapply and_right;exact HP|eapply and_left;eapply and_right;exact HP|
    eapply and_left;eapply and_right;eapply and_right;exact HG|].
   eapply transitive;[exact (ArithmeticOffsetLookupBudget.dominates G (substitutions P) (src_bound P) (context_bound P) E B HE HB)|
   exact (head_capacity G P HC)].
 - eapply ArithmeticOffsetContextBounds.lifted;
   [exact HC|eapply and_left;exact HP|eapply and_left;eapply and_right;exact HG|
    eapply and_left;exact HG|eapply and_right;eapply and_right;eapply and_right;exact HP].
Defined.
Definition point_step G P I n D k E (HM:derives G (model P I (Succ (context_bound P))))
 (HC:derives G (conditions P)) (HP:derives G (before (property P I) D))
 (HF:derives G (insertion I (Succ (context_bound P)) n D k E)) : derives G (result P D n k E).
Proof.
 pose proof (push 6 (context_bound P) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 6 (context_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 eapply ArithmeticOffsetContextRules.cases;[exact HM|exact HF| |].
 - unfold raise;rewrite result_rename.
   match goal with |-derives ?C _=>
   pose proof (base_argument C P n D k E 0 (here _ _)) as EN;
   pose proof (base_argument C P n D k E 1 (here _ _)) as ED;
   pose proof (base_argument C P n D k E 2 (here _ _)) as EK;
   pose proof (base_argument C P n D k E 3 (here _ _)) as EE end.
   cbn [base_arguments nth] in EN,ED,EK,EE.
   eapply result_equal;[exact ED|exact EN|exact EK|exact EE|].
   apply and_intro;[apply zero|apply and_intro].
   + eapply and_left;eapply and_right;eapply and_right;eapply and_right;apply here.
   + apply and_intro.
     * eapply and_left;eapply and_right;eapply and_right;apply here.
     * eapply and_right;eapply and_right;eapply and_right;eapply and_right;apply here.
 - unfold raise;rewrite result_rename.
   match goal with |-derives ?C _=>
   pose proof (lift_argument C P I (Succ (context_bound P)) n D k E 0 (here _ _)) as EN;
   pose proof (lift_argument C P I (Succ (context_bound P)) n D k E 1 (here _ _)) as ED;
   pose proof (lift_argument C P I (Succ (context_bound P)) n D k E 2 (here _ _)) as EK;
   pose proof (lift_argument C P I (Succ (context_bound P)) n D k E 3 (here _ _)) as EE end.
   cbn [lift_arguments nth] in EN,ED,EK,EE.
   eapply result_equal;[exact ED|exact EN|exact EK|exact EE|].
   eapply lift_result;[relax PC| |eapply and_right;eapply and_right;apply here| |].
   + eapply prior;[relax PP| |eapply and_left;eapply and_right;apply here].
     eapply right_equality;[exact ED|apply first_bound].
   + apply under;exact (variable_bound 6 (context_bound P) G 3 ltac:(lia)).
   + apply under;exact (variable_bound 6 (context_bound P) G 5 ltac:(lia)).
Defined.
Definition at_step G P I D (HM:derives G (model P I (Succ (context_bound P))))
 (HC:derives G (conditions P)) (HP:derives G (before (property P I) D)) : derives G (at_code P I D).
Proof.
 pose proof (push 3 (context_bound P) G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 (context_bound P) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 3 (context_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PC|relax PP|apply here].
Defined.
Definition all_valid G P I (HM:derives G (model P I (Succ (context_bound P)))) (HC:derives G (conditions P)) :
 derives G (All (property P I)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HC) as PC;rewrite conditions_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P I)) end.
 apply here.
Defined.
Definition valid G P I n D k E (HM:derives G (model P I (Succ (context_bound P)))) (HC:derives G (conditions P))
 (HF:derives G (insertion I (Succ (context_bound P)) n D k E)) : derives G (result P D n k E).
Proof.
 pose proof (all_elim G _ D (all_valid G P I HM HC)) as H;rewrite property_inst in H.
 exact (use_at G P I D n k E H HF).
Defined.
Definition exists_valid G P (HC:derives G (conditions P)) :
 derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ (context_bound P)))
 (And (model (rename_parameters S P) (Var 0) (Succ (shift_term (context_bound P))))
      (All (property (rename_parameters S P) (Var 0))))).
Proof.
 pose proof (renaming _ _ S HC) as PC;rewrite conditions_rename in PC.
 eapply ex_elim;[exact (exists_model G P (Succ (context_bound P)))|].
 apply fresh_exists,and_intro;[eapply and_left;apply here|].
 apply and_intro;[eapply and_right;apply here|].
 eapply all_valid;[eapply and_right;apply here|relax PC].
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (model (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 34) (Var 33) (Var 32) (Var 31) (Var 30)) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13)) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5)) (Var 4) (Succ (context_bound (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 34) (Var 33) (Var 32) (Var 31) (Var 30)) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13)) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5))))) (Imp (conditions (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 34) (Var 33) (Var 32) (Var 31) (Var 30)) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13)) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5))) (Imp (insertion (Var 4) (Succ (context_bound (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 34) (Var 33) (Var 32) (Var 31) (Var 30)) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13)) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5)))) (Var 3) (Var 2) (Var 1) (Var 0)) (result (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 34) (Var 33) (Var 32) (Var 31) (Var 30)) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13)) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5)) (Var 2) (Var 3) (Var 1) (Var 0)))))))))))))))))))))))))))))))))))))))).
Proof. do 35 apply all_intro;do 3 apply imp_intro;
 eapply (valid _ (OffsetContextParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 34) (Var 33) (Var 32) (Var 31) (Var 30)) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13)) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5)) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticOffsetContextInvariant.
Print Assumptions ArithmeticOffsetContextInvariant.all_valid.
Print Assumptions ArithmeticOffsetContextInvariant.valid.
Print Assumptions ArithmeticOffsetContextInvariant.exists_valid.
Print Assumptions ArithmeticOffsetContextInvariant.universal.
