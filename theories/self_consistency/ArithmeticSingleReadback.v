(** Actual singleton Push graphs preserve a supplied argument readback. Identity tails, their quotation, the output entry bound and the paired environment fact are all derived internally. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSingleReadbackSyntax ArithmeticSingleReadbackValues ArithmeticPushEnvironmentViews ArithmeticHereditaryFacts ArithmeticEnvironmentReadbackProgram.
Module ArithmeticSingleReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSingleReadbackSyntax.ArithmeticSingleReadbackSyntax ArithmeticSingleReadbackValues.ArithmeticSingleReadbackValues.
Definition with_source G P n u v c E F D (HM:derives G (conditions P))
 (HE:derives G (base P n u D E))
 (HF:derives G (pushed P n v F)) (HR:derives G (readback P n u c v))
 (HB:derives G (Le (ArithmeticEnvironmentReadbackProgram.query n E F (budget P)) (bound P))) :
 derives G (reads P n E F).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite base_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite pushed_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite readback_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,budget_rename,bound_rename in PHB.
 eapply ex_elim;[exact (ArithmeticPushEnvironmentViews.base_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) n v F (worker_model G P HM) HF)|].
 unfold shift_formula;rewrite reads_rename.
 eapply values;[relax PHM|relax PHE|eapply and_right;apply here|relax PHR|relax PHB].
Defined.
Definition single_reads G P n u v c E F (HM:derives G (conditions P))
 (HE:derives G (pushed P n u E))
 (HF:derives G (pushed P n v F)) (HR:derives G (readback P n u c v)) :
 derives G (reads P n E F).
Proof.
 pose proof (head_bound G P n u v E F HM HE HF) as HB.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite pushed_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite pushed_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite readback_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,budget_rename,bound_rename in PHB.
 eapply ex_elim;[exact (ArithmeticPushEnvironmentViews.base_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) n u E (worker_model G P HM) HE)|].
 unfold shift_formula;rewrite reads_rename.
 eapply with_source;[relax PHM|eapply and_right;apply here|relax PHF|relax PHR|relax PHB].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 16
 (let P:=SingleReadbackParameters (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) in
 let n:=Var 5 in let u:=Var 4 in let v:=Var 3 in let c:=Var 2 in let E:=Var 1 in let F:=Var 0 in
 Imp (conditions P) (Imp (pushed P n u E) (Imp (pushed P n v F) (Imp (readback P n u c v) (reads P n E F))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 16 apply all_intro;do 4 apply imp_intro;eapply single_reads;[apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticSingleReadback.
