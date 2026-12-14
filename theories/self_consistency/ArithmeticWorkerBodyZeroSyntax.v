(** Project successful zero-rank hereditary replacement to raw replacement
    in a second least table over the identical syntax model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticPairDeductions.
Module ArithmeticWorkerBodyZeroSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.

Definition hered W H n E t u:=ArithmeticHereditaryFacts.fact H (Succ W) ArithmeticHereditaryProgram.Replace [Zero;n;E;t;u].
Definition raw W T n E t u:=ArithmeticRawReplacementProgram.fact T (Succ W) ArithmeticRawReplacementProgram.Replace [n;E;t;u].
Definition point W H T t n E u:=Imp (hered W H n E t u) (raw W T n E t u).
Definition at_code W H T t:=alls 3 W (point (up 3 W) (up 3 H) (up 3 T) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property W H T:=at_code (shift_term W) (shift_term H) (shift_term T) (Var 0).
Lemma point_bounded W H T t n E u : bounded (point W H T t n E u).
Proof. apply bounded_imp;apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma point_rename W H T t n E u f : rename_formula f (point W H T t n E u)=point (rename_term f W) (rename_term f H) (rename_term f T) (rename_term f t) (rename_term f n) (rename_term f E) (rename_term f u).
Proof. unfold point,hered,raw;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma point_subst W H T t n E u f : subst_formula f (point W H T t n E u)=point (subst_term f W) (subst_term f H) (subst_term f T) (subst_term f t) (subst_term f n) (subst_term f E) (subst_term f u).
Proof. unfold point,hered,raw;cbn [subst_formula];unfold ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Lemma at_bounded W H T t : bounded (at_code W H T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W H T t f : rename_formula f (at_code W H T t)=at_code (rename_term f W) (rename_term f H) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W H T t s : subst_formula s (at_code W H T t)=at_code (subst_term s W) (subst_term s H) (subst_term s T) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W H T t : inst t (property W H T)=at_code W H T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W H T f : rename_formula (lift_rename f) (property W H T)=property (rename_term f W) (rename_term f H) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W H T : past (property W H T)=before (property (shift_term W) (shift_term H) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.

Definition use G W H T t n E u (I:derives G (at_code W H T t)) (F:derives G (hered W H n E t u)) : derives G (raw W T n E t u).
Proof.
 pose (s:=fun j=>match j with 0=>u|1=>E|_=>n end).
 assert (B:forall j,j<3->derives G (Le (s j) W)).
 { intros [|[|[|j]]] HJ;try lia;apply reflects;first
 [exact (ArithmeticCheckerFacts.field_bound G H (Succ W) Shift [Zero;n;E;t;u] 4 F)|
  exact (ArithmeticCheckerFacts.field_bound G H (Succ W) Shift [Zero;n;E;t;u] 2 F)|
  exact (ArithmeticCheckerFacts.field_bound G H (Succ W) Shift [Zero;n;E;t;u] 1 F)]. }
 pose proof (assigned 3 G W _ s B I) as D;rewrite point_subst,!assign_up in D;exact (imp_elim _ _ _ D F).
Defined.
Definition child G W H T t a (I:derives G (before (property W H T) t)) (B:derives G (Le (Succ a) t)) : derives G (at_code W H T a).
Proof. pose proof (use_row G _ t a I B) as D;rewrite property_inst in D;exact D. Defined.
Definition capacity G n E t u r : derives G (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u])
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;u])).
Proof. unfold ArithmeticRawReplacementProgram.query,ArithmeticHereditaryProgram.query,invoke;
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;cbn;lia|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
End ArithmeticWorkerBodyZeroSyntax.
