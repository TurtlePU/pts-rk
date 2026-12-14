(** Complete source-context induction constructs every in-range original
    Lookup, retaining an elementary envelope independent of context depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticStrongInduction ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticContextLookupTotalSyntax ArithmeticContextLookupTotalNodes.
Module ArithmeticContextLookupTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Import ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticContextLookupTotalSyntax.ArithmeticContextLookupTotalSyntax.
Definition empty_step G P B R n D i (HI:derives G (Le (Succ i) n)) :
 branch context_empty G B R (Succ B) (invoke Context [n;D]) (result P B R D i).
Proof.
 unfold branch;change (derives (matrix context_empty R (Succ B) (invoke Context [n;D])::G) (raise 0 (result P B R D i))).
 rewrite raise_zero;apply false_elim.
 match goal with |-derives ?C _=>pose proof (argument C context_empty R (Succ B) Context [Zero;atom GEmpty] [n;D] 0 eq_refl (here _ _)) as EN end.
 cbn [nth] in EN;unfold up in EN;rewrite term_identity in EN.
 eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply forward;[apply arithmetic,order_zero|eapply right_equality;[apply symmetry;exact EN|relax HI]].
Defined.
Definition extension_step G P B R n D i
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (HP:derives G (before (property P B R) D))
 (HF:derives G (fact R (Succ B) Context [n;D])) (HI:derives G (Le (Succ i) n)) :
 branch context_extend G B R (Succ B) (invoke Context [n;D]) (result P B R D i).
Proof.
 assert (BN:derives G (Le n B)) by (apply reflects;exact (field_bound G R (Succ B) Context [n;D] 0 HF)).
 assert (BD:derives G (Le D B)) by (apply reflects;exact (field_bound G R (Succ B) Context [n;D] 1 HF)).
 pose proof (push 3 B G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 3 B G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (push 3 B G _ HC) as PHC;unfold raise in PHC;rewrite covers_rename in PHC;cbn [map rename_term] in PHC.
 pose proof (push 3 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (push 3 B G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN.
 pose proof (push 3 B G _ BD) as PBD;unfold raise in PBD;cbn [rename_formula] in PBD;cbn [map rename_term] in PBD.
 pose proof (push 3 B G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;cbn [map rename_term] in PHI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C context_extend R (Succ B) Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)] [n;D] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C context_extend R (Succ B) Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)] [n;D] 1 eq_refl (here _ _)) as ED;
 pose proof (premise C context_extend R (Succ B) (invoke Context [n;D]) 0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HC0;
 pose proof (premise C context_extend R (Succ B) (invoke Context [n;D]) 1 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA0 end.
 cbn [nth] in EN,ED.
 eapply context_equal;[exact ED|].
 eapply ArithmeticContextLookupTotalNodes.extension_node;[relax PHM|relax PMR|relax PHC| | | |exact HC0|exact HA0|].
 - eapply left_equality;[apply symmetry;exact EN|relax PBN].
 - eapply left_equality;[apply symmetry;exact ED|relax PBD].
 - eapply right_equality;[apply symmetry;exact EN|relax PHI].
 - eapply prior;[relax PHP|eapply right_equality;[exact ED|apply first_bound]].
Defined.
Definition point_step G P B R n D i
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (HP:derives G (before (property P B R) D))
 (HF:derives G (fact R (Succ B) Context [n;D])) (HI:derives G (Le (Succ i) n)) : derives G (result P B R D i).
Proof.
 eapply checker;[|exact MR|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [context_empty;context_extend] G B R (Succ B) (invoke Context [n;D]) (result P B R D i)).
 split;[exact (empty_step G P B R n D i HI)|split;[exact (extension_step G P B R n D i HM MR HC HP HF HI)|exact tt]].
Defined.
Definition at_step G P B R D
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (HP:derives G (before (property P B R) D)) : derives G (at_code P B R D).
Proof.
 pose proof (push 2 B G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 2 B G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (push 2 B G _ HC) as PHC;unfold raise in PHC;rewrite covers_rename in PHC;cbn [map rename_term] in PHC.
 pose proof (push 2 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map rename_term] in PHP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PHM|relax PMR|relax PHC|relax PHP|apply under,here|apply here].
Defined.
Definition all_total G P B R
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 : derives G (All (property P B R)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S MR) as PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (renaming _ _ S HC) as PHC;rewrite covers_rename in PHC;cbn [map rename_term] in PHC.
 apply all_intro,imp_intro;eapply at_step;[relax PHM|relax PMR|relax PHC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P B R)) end.
 apply here.
Defined.
Definition lookup_total G P B R n D i
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (HF:derives G (fact R (Succ B) Context [n;D])) (HI:derives G (Le (Succ i) n)) : derives G (result P B R D i).
Proof. pose proof (all_elim G _ D (all_total G P B R HM MR HC)) as H;rewrite property_inst in H;exact (use_at G P B R D n i H HF HI). Defined.
Definition sentence:=All (All (All (All (All (All (All
 (Imp (conditions (OffsetShiftCoherenceParameters (Var 6) (Var 5) (Var 4) (Var 3) (Var 2)))
 (Imp (model (Var 1) (Var 0) (Succ (Var 1)))
 (Imp (covers (OffsetShiftCoherenceParameters (Var 6) (Var 5) (Var 4) (Var 3) (Var 2)) (Var 1))
 (All (property (OffsetShiftCoherenceParameters (Var 6) (Var 5) (Var 4) (Var 3) (Var 2)) (Var 1) (Var 0)))))))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;repeat apply all_intro;apply imp_intro,imp_intro,imp_intro;apply all_total;[apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticContextLookupTotality.
Print Assumptions ArithmeticContextLookupTotality.lookup_total.
Print Assumptions ArithmeticContextLookupTotality.universal.
