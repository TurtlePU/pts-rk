(** Closed EA construction of the original interchanged Substitute fact and its target model. Every auxiliary table is constructed internally; all remaining premises are original source model/facts and numerical cutoff guards. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchange ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeModelBounds ArithmeticSubstitutionInterchangeModelSyntax ArithmeticSubstitutionInterchangeModels ArithmeticHornModelSubstitution.
Module ArithmeticSubstitutionInterchangeConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeModelBounds.ArithmeticSubstitutionInterchangeModelBounds ArithmeticSubstitutionInterchangeModelSyntax.ArithmeticSubstitutionInterchangeModelSyntax.
Definition result C j w h x:=BEx (storage C)
 (And (model (shift_term (output C)) (Var 0) (Succ (shift_term (output C))))
 (fact (Var 0) (Succ (shift_term (output C))) Substitute [shift_term j;shift_term w;shift_term h;shift_term x])).
Lemma result_rename C j w h x f : rename_formula f (result C j w h x)=result (rename_term f C) (rename_term f j) (rename_term f w) (rename_term f h) (rename_term f x).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite model_rename,fact_rename;cbn [rename_term map];rewrite !rename_shift,storage_rename,output_rename;reflexivity. Qed.
Lemma result_subst C j w h x f : subst_formula f (result C j w h x)=result (subst_term f C) (subst_term f j) (subst_term f w) (subst_term f h) (subst_term f x).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite ArithmeticHornModelSubstitution.original_model_subst,fact_subst;cbn [subst_term map];rewrite !lift_shift,storage_subst,output_subst;reflexivity. Qed.
Definition introduce G C j w h x D (BD:derives G (Le D (storage C))) (MD:derives G (model (output C) D (Succ (output C))))
 (HF:derives G (fact D (Succ (output C)) Substitute [j;w;h;x])) : derives G (result C j w h x).
Proof. apply (ex_intro _ _ D);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticHornModelSubstitution.original_model_subst,fact_subst;cbn [subst_term map replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact BD|apply and_intro;assumption]. Defined.
Definition from_tables G C R n j k u v sv t s x h w S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 (MR:derives G (model C R (Succ C)))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (fact R (Succ C) Scope [Succ (Succ n);t]))
 (HU:derives G (fact R (Succ C) Scope [Succ n;u]))
 (HV:derives G (fact R (Succ C) Scope [n;v]))
 (Hfirst:derives G (fact R (Succ C) Substitute [j;u;t;s]))
 (Hsecond:derives G (fact R (Succ C) Substitute [k;v;s;x]))
 (HR:derives G (fact R (Succ C) Shift [j;v;sv]))
 (Hthird:derives G (fact R (Succ C) Substitute [Succ k;sv;t;h]))
 (HW:derives G (fact R (Succ C) Substitute [k;v;u;w]))
 (BD:derives G (Le D1 (storage C))) (HP:derives G (point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)) : derives G (result C j w h x).
Proof.
 pose proof (ArithmeticSubstitutionInterchangeModels.ready G C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 MR HP) as HM.
 eapply introduce;[exact BD|exact (ArithmeticSubstitutionInterchangeSetup.output_model G (instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2) HM)|].
 exact (ArithmeticSubstitutionInterchange.source_interchange G (instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2) n j k u v sv t s x h w HM HJ HK HS HU HV Hfirst Hsecond HR Hthird HW). Defined.
Definition construct G C R n j k u v sv t s x h w (MR:derives G (model C R (Succ C)))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (fact R (Succ C) Scope [Succ (Succ n);t]))
 (HU:derives G (fact R (Succ C) Scope [Succ n;u]))
 (HV:derives G (fact R (Succ C) Scope [n;v]))
 (Hfirst:derives G (fact R (Succ C) Substitute [j;u;t;s]))
 (Hsecond:derives G (fact R (Succ C) Substitute [k;v;s;x]))
 (HR:derives G (fact R (Succ C) Shift [j;v;sv]))
 (Hthird:derives G (fact R (Succ C) Substitute [Succ k;sv;t;h]))
 (HW:derives G (fact R (Succ C) Substitute [k;v;u;w])) : derives G (result C j w h x).
Proof.
 pose proof (ArithmeticSubstitutionInterchangeModels.construct G C) as Hmodels.
 pose proof (push 13 (storage C) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term map] in PMR.
 pose proof (push 13 (storage C) G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push 13 (storage C) G _ HK) as PHK;unfold raise in PHK;cbn [rename_term map] in PHK.
 pose proof (push 13 (storage C) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 13 (storage C) G _ HU) as PHU;unfold raise in PHU;rewrite fact_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (push 13 (storage C) G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (push 13 (storage C) G _ Hfirst) as PHfirst;unfold raise in PHfirst;rewrite fact_rename in PHfirst;cbn [rename_term map] in PHfirst.
 pose proof (push 13 (storage C) G _ Hsecond) as PHsecond;unfold raise in PHsecond;rewrite fact_rename in PHsecond;cbn [rename_term map] in PHsecond.
 pose proof (push 13 (storage C) G _ HR) as PHR;unfold raise in PHR;rewrite fact_rename in PHR;cbn [rename_term map] in PHR.
 pose proof (push 13 (storage C) G _ Hthird) as PHthird;unfold raise in PHthird;rewrite fact_rename in PHthird;cbn [rename_term map] in PHthird.
 pose proof (push 13 (storage C) G _ HW) as PHW;unfold raise in PHW;rewrite fact_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (ArithmeticClauseAssignments.variable_bound 13 (storage C) G 1 ltac:(lia)) as BD;unfold up in BD;rewrite storage_rename in BD.
 unfold package in Hmodels;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hmodels].
 unfold raise;rewrite result_rename.
 eapply (from_tables _ (up 13 C) (up 13 R) (up 13 n) (up 13 j) (up 13 k) (up 13 u) (up 13 v) (up 13 sv) (up 13 t) (up 13 s) (up 13 x) (up 13 h) (up 13 w) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under;exact PMR|apply under;exact PHJ|apply under;exact PHK|apply under;exact PHS|apply under;exact PHU|apply under;exact PHV|apply under;exact PHfirst|apply under;exact PHsecond|apply under;exact PHR|apply under;exact PHthird|apply under;exact PHW|apply under;exact BD|apply here]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 13 (Imp (model (Var 12) (Var 11) (Succ (Var 12))) (Imp (Le (Var 9) (Var 8)) (Imp (Le (Var 8) (Var 10)) (Imp (fact (Var 11) (Succ (Var 12)) Scope [Succ (Succ (Var 10));(Var 4)]) (Imp (fact (Var 11) (Succ (Var 12)) Scope [Succ (Var 10);(Var 7)]) (Imp (fact (Var 11) (Succ (Var 12)) Scope [(Var 10);(Var 6)]) (Imp (fact (Var 11) (Succ (Var 12)) Substitute [(Var 9);(Var 7);(Var 4);(Var 3)]) (Imp (fact (Var 11) (Succ (Var 12)) Substitute [(Var 8);(Var 6);(Var 3);(Var 2)]) (Imp (fact (Var 11) (Succ (Var 12)) Shift [(Var 9);(Var 6);(Var 5)]) (Imp (fact (Var 11) (Succ (Var 12)) Substitute [Succ (Var 8);(Var 5);(Var 4);(Var 1)]) (Imp (fact (Var 11) (Succ (Var 12)) Substitute [(Var 8);(Var 6);(Var 7);(Var 0)]) (result (Var 12) (Var 9) (Var 0) (Var 1) (Var 2))))))))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 13 apply all_intro;do 11 apply imp_intro;eapply construct;[apply under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticSubstitutionInterchangeConstruction.
