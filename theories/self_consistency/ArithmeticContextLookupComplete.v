(** Lookup existence in any sufficiently large ORIGINAL model. Auxiliary
    models and every lookup are constructed internally; only source Context,
    in-range index, genuine models and the numerical cover are premises. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticModelCarrier ArithmeticContextLookupTotalSyntax ArithmeticContextLookupTotality ArithmeticContextLookupModelSyntax ArithmeticContextLookupModels.
Module ArithmeticContextLookupComplete.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Import ArithmeticContextLookupModelSyntax.ArithmeticContextLookupModelSyntax.

Definition certificate V W T D i:=BEx V (fact (shift_term T) (Succ (shift_term W)) Lookup [shift_term D;shift_term i;Var 0]).
Lemma certificate_bounded V W T D i : bounded (certificate V W T D i).
Proof. apply bounded_ex,fact_bounded. Qed.
Lemma certificate_rename V W T D i f : rename_formula f (certificate V W T D i)=
 certificate (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f D) (rename_term f i).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite fact_rename;cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst V W T D i f : subst_formula f (certificate V W T D i)=
 certificate (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f D) (subst_term f i).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite fact_subst;cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G V W T D i u (BU:derives G (Le u V)) (HL:derives G (fact T (Succ W) Lookup [D;i;u])) :
 derives G (certificate V W T D i).
Proof. apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero];rewrite fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption. Defined.
Definition from_result G P B R W T D i (HM:derives G (conditions P)) (MT:derives G (model W T (Succ W)))
 (CW:derives G (Le (completion_bound P) W)) (HL:derives G (ArithmeticContextLookupTotalSyntax.result P B R D i)) :
 derives G (certificate (offset_bound P) W T D i).
Proof.
 pose proof (push 3 (Add B (offset_bound P)) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (Add B (offset_bound P)) G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 3 (Add B (offset_bound P)) G _ CW) as PC;unfold raise in PC;cbn [rename_formula] in PC.
 unfold ArithmeticContextLookupTotalSyntax.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite certificate_rename.
 eapply (introduce _ _ _ _ _ _ (Var 0)).
 - eapply (ArithmeticOffsetShiftCoherenceSyntax.renamed_field _ (up_parameters 3 P) Zero (Succ (up 3 i)) (Var 1) (Var 0) 3).
   eapply and_left;eapply and_right;apply here.
 - eapply ArithmeticModelCarrier.original_fact;[relax PC|exact (completion_model _ (up_parameters 3 P) (under _ _ _ PM))|relax PT|eapply and_right;eapply and_right;apply here].
Defined.
Definition in_models G B R W T A O U n D i (MP:derives G (point B A O U))
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (CW:derives G (Le (completion_limit B) W))
 (HF:derives G (fact R (Succ B) Context [n;D])) (HI:derives G (Le (Succ i) n)) :
 derives G (certificate (offset_limit B) W T D i).
Proof.
 eapply (from_result G (instance B A O U) B R W T D i);[exact (ready G B A O U MP)|exact MT|exact CW|].
 eapply ArithmeticContextLookupTotality.lookup_total;[exact (ready G B A O U MP)|exact MR|apply capacities|exact HF|exact HI].
Defined.
Definition complete G B R W T n D i
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (CW:derives G (Le (completion_limit B) W))
 (HF:derives G (fact R (Succ B) Context [n;D])) (HI:derives G (Le (Succ i) n)) :
 derives G (certificate (offset_limit B) W T D i).
Proof.
 pose proof (push 3 (storage B) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR;rewrite ?completion_limit_rename in PMR.
 pose proof (push 3 (storage B) G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT;cbn [map rename_term] in PMT;rewrite ?completion_limit_rename in PMT.
 pose proof (push 3 (storage B) G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW;rewrite ?completion_limit_rename in PCW.
 pose proof (push 3 (storage B) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?completion_limit_rename in PHF.
 pose proof (push 3 (storage B) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;cbn [map rename_term] in PHI;rewrite ?completion_limit_rename in PHI.
 pose proof (ArithmeticContextLookupModels.construct G B) as EX;unfold package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite certificate_rename,offset_limit_rename.
 eapply in_models;[apply here|relax PMR|relax PMT|relax PCW|relax PHF|relax PHI].
Defined.
Definition sentence:=All (All (All (All (All (All (All
 (Imp (model (Var 6) (Var 5) (Succ (Var 6))) (Imp (model (Var 4) (Var 3) (Succ (Var 4)))
 (Imp (Le (completion_limit (Var 6)) (Var 4)) (Imp (fact (Var 5) (Succ (Var 6)) Context [Var 2;Var 1])
 (Imp (Le (Succ (Var 0)) (Var 2)) (certificate (offset_limit (Var 6)) (Var 4) (Var 3) (Var 1) (Var 0))))))))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;repeat apply all_intro;do 5 apply imp_intro;eapply complete;
 [apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticContextLookupComplete.
Print Assumptions ArithmeticContextLookupComplete.complete.
Print Assumptions ArithmeticContextLookupComplete.universal.
