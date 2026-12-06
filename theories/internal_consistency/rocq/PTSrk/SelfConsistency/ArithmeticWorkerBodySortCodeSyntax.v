(** The numerical code of an open annotated term is controlled by its node
    count, its context depth and its actual sort payloads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticPairDeductions ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport ArithmeticRawExponentBudget.
Module ArithmeticWorkerBodySortCodeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.

Definition result K s t:=ArithmeticRawExponentBudget.result K Zero s t.
Definition model S R C H V T:=And (ArithmeticCheckerFacts.model S R (Succ S))
 (And (ArithmeticTermNodesProgram.model C H) (ArithmeticWorkerBodySortSupport.model V T)).
Lemma model_rename S R C H V T f : rename_formula f (model S R C H V T)=model (rename_term f S) (rename_term f R) (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T).
Proof. unfold model;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticTermNodesProgram.model_rename,ArithmeticWorkerBodySortSupport.model_rename;reflexivity. Qed.
Definition point S R C H V T K t n s:=Imp (ArithmeticCheckerFacts.fact R (Succ S) Scope [n;t])
 (Imp (ArithmeticTermNodesProgram.fact C H t s) (Imp (ArithmeticWorkerBodySortSupport.fact V T K t)
 (Imp (Le (Add n s) K) (result K s t)))).
Definition at_code S R C H V T K t:=alls 2 (Add S C) (point (up 2 S) (up 2 R) (up 2 C) (up 2 H) (up 2 V) (up 2 T) (up 2 K) (up 2 t) (Var 1) (Var 0)).
Definition property S R C H V T K:=at_code (shift_term S) (shift_term R) (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term K) (Var 0).
Lemma point_bounded S R C H V T K t n s : bounded (point S R C H V T K t n s).
Proof. repeat apply bounded_imp;try apply ArithmeticCheckerFacts.fact_bounded;constructor. Qed.
Lemma point_rename S R C H V T K t n s f : rename_formula f (point S R C H V T K t n s)=point (rename_term f S) (rename_term f R) (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f K) (rename_term f t) (rename_term f n) (rename_term f s).
Proof. unfold point,result;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticTermNodesProgram.fact_rename,ArithmeticWorkerBodySortSupport.fact_rename,ArithmeticRawExponentBudget.result_rename;reflexivity. Qed.
Lemma at_rename S R C H V T K t f : rename_formula f (at_code S R C H V T K t)=at_code (rename_term f S) (rename_term f R) (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f K) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst S R C H V T K t n s f : subst_formula f (point S R C H V T K t n s)=point (subst_term f S) (subst_term f R) (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) (subst_term f K) (subst_term f t) (subst_term f n) (subst_term f s).
Proof. unfold point,result;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticTermNodesProgram.fact_subst,ArithmeticWorkerBodySortSupport.fact_subst,ArithmeticRawExponentBudget.result_subst;reflexivity. Qed.
Lemma at_subst S R C H V T K t f : subst_formula f (at_code S R C H V T K t)=at_code (subst_term f S) (subst_term f R) (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) (subst_term f K) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma at_bounded S R C H V T K t : bounded (at_code S R C H V T K t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma property_inst S R C H V T K t : inst t (property S R C H V T K)=at_code S R C H V T K t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename S R C H V T K f : rename_formula (lift_rename f) (property S R C H V T K)=property (rename_term f S) (rename_term f R) (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f K).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property S R C H V T K : past (property S R C H V T K)=before (property (shift_term S) (shift_term R) (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use G S R C H V T K t n s (row:derives G (at_code S R C H V T K t))
 (sc:derives G (ArithmeticCheckerFacts.fact R (Succ S) Scope [n;t]))
 (nodes:derives G (ArithmeticTermNodesProgram.fact C H t s)) (support:derives G (ArithmeticWorkerBodySortSupport.fact V T K t))
 (nk:derives G (Le (Add n s) K)) : derives G (result K s t).
Proof.
 pose (a:=fun i=>match i with 0=>s|_=>n end).
 assert (room:forall j,j<2->derives G (Le (a j) (Add S C))).
 { intros [|[|j]] HJ;try lia;eapply transitive;[apply reflects;exact (field_bound G H (Succ C) Context [t;s] 1 nodes)|apply extend_left|
  apply reflects;exact (field_bound G R (Succ S) Scope [n;t] 0 sc)|apply extend_right]. }
 pose proof (assigned 2 G _ _ a room row) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D sc) nodes) support) nk).
Defined.
Definition child G S R C H V T K t a (I:derives G (before (property S R C H V T K) t)) (B:derives G (Le (Succ a) t)) : derives G (at_code S R C H V T K a).
Proof. pose proof (use_row G _ t a I B) as D;rewrite property_inst in D;exact D. Defined.
End ArithmeticWorkerBodySortCodeSyntax.
