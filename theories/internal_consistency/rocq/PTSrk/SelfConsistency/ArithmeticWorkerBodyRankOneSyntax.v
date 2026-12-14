(** Induction formula for successful rank-one hereditary replacement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticPairDeductions ArithmeticEnvironmentNodesSetup ArithmeticBoundedTermNodes ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyRankOneCounts.
Module ArithmeticWorkerBodyRankOneSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.


Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup ArithmeticWorkerBodyRankOneCounts.ArithmeticWorkerBodyRankOneCounts.
Definition weight:=ArithmeticWorkerBodyRankOneWeight.weight.
Definition one P H n E t u:=ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) ArithmeticHereditaryProgram.Replace [Succ Zero;n;E;t;u].
Definition point P H b t n E u:=Imp (one P H n E t u) (Imp (Le (weight b t) (entry_bound P))
 (Imp (listed (at_budget P b) E) (count P (weight b t) u))).
Definition at_code P H b t:=alls 3 (raw_bound P) (point (up_parameters 3 P) (up 3 H) (up 3 b) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property P H b:=at_code (rename_parameters Datatypes.S P) (shift_term H) (shift_term b) (Var 0).
Lemma point_bounded P H b t n E u : bounded (point P H b t n E u).
Proof. repeat (apply bounded_imp);[apply ArithmeticCheckerFacts.fact_bounded|constructor|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticBoundedTermNodes.entry_bounded]. Qed.
Lemma point_rename P H b t n E u f : rename_formula f (point P H b t n E u)=point (rename_parameters f P) (rename_term f H) (rename_term f b) (rename_term f t) (rename_term f n) (rename_term f E) (rename_term f u).
Proof. unfold point,one;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,listed_rename,count_rename;reflexivity. Qed.
Lemma point_subst P H b t n E u f : subst_formula f (point P H b t n E u)=point (subst_parameters f P) (subst_term f H) (subst_term f b) (subst_term f t) (subst_term f n) (subst_term f E) (subst_term f u).
Proof. unfold point,one,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,listed_subst,count_subst;reflexivity. Qed.
Lemma at_bounded P H b t : bounded (at_code P H b t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename P H b t f : rename_formula f (at_code P H b t)=at_code (rename_parameters f P) (rename_term f H) (rename_term f b) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename,up_parameters_rename;reflexivity. Qed.
Lemma at_subst P H b t s : subst_formula s (at_code P H b t)=at_code (subst_parameters s P) (subst_term s H) (subst_term s b) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up,up_parameters_subst;reflexivity. Qed.
Lemma property_inst P H b t : inst t (property P H b)=at_code P H b t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P H b f : rename_formula (lift_rename f) (property P H b)=property (rename_parameters f P) (rename_term f H) (rename_term f b).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P H b : past (property P H b)=before (property (rename_parameters Datatypes.S P) (shift_term H) (shift_term b)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use G P H b t n E u (I:derives G (at_code P H b t)) (F:derives G (one P H n E t u))
 (B:derives G (Le (weight b t) (entry_bound P))) (L:derives G (listed (at_budget P b) E)) : derives G (count P (weight b t) u).
Proof.
 pose (s:=fun j=>match j with 0=>u|1=>E|_=>n end).
 assert (cap:forall j,j<3->derives G (Le (s j) (raw_bound P))).
 { intros [|[|[|j]]] HJ;try lia;apply reflects;first
 [exact (ArithmeticCheckerFacts.field_bound G H (Succ (raw_bound P)) Shift [Succ Zero;n;E;t;u] 4 F)|
  exact (ArithmeticCheckerFacts.field_bound G H (Succ (raw_bound P)) Shift [Succ Zero;n;E;t;u] 2 F)|
  exact (ArithmeticCheckerFacts.field_bound G H (Succ (raw_bound P)) Shift [Succ Zero;n;E;t;u] 1 F)]. }
 pose proof (assigned 3 G _ _ s cap I) as D;rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D F) B) L).
Defined.
Definition child G P H b t a (I:derives G (before (property P H b) t)) (B:derives G (Le (Succ a) t)) : derives G (at_code P H b a).
Proof. pose proof (use_row G _ t a I B) as D;rewrite property_inst in D;exact D. Defined.
End ArithmeticWorkerBodyRankOneSyntax.
