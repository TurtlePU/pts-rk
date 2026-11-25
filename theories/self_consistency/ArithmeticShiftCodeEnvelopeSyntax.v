(** A bounded induction interface for affine-exponent Shift bounds.
    The original input Scope supplies variable-index bounds; the fixed
    context reserve also covers every annotated recursive child. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticRawExponentBudget ArithmeticNaturalCodeEnvelope ArithmeticScopeViews
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticTermNodesPositive ArithmeticFactTransport ArithmeticTreeCodes ArithmeticAdditionOrder.
Module ArithmeticShiftCodeEnvelopeSyntax.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.

Definition result:=ArithmeticRawExponentBudget.result.
Definition point W T V H K e t n k u s:=Imp (ArithmeticTermNodesProgram.fact V H t s)
 (Imp (fact T (Succ W) Scope [n;t]) (Imp (fact T (Succ W) Shift [k;t;u])
 (Imp (Le (Add n s) K) (Imp (envelope e t) (result K e s u))))).
Definition at_code W T V H K e t:=alls 4 (Add W V)
 (point (up 4 W) (up 4 T) (up 4 V) (up 4 H) (up 4 K) (up 4 e) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W T V H K e:=at_code (shift_term W) (shift_term T) (shift_term V) (shift_term H) (shift_term K) (shift_term e) (Var 0).
Lemma point_bounded W T V H K e t n k u s : bounded (point W T V H K e t n k u s).
Proof. apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply bounded_imp;constructor]]]]. Qed.
Lemma at_bounded W T V H K e t : bounded (at_code W T V H K e t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T V H K e t n k u s f : rename_formula f (point W T V H K e t n k u s)=
 point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H)
 (rename_term f K) (rename_term f e) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f u) (rename_term f s).
Proof. unfold point,result;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.fact_rename,!fact_rename,envelope_rename,ArithmeticRawExponentBudget.result_rename;reflexivity. Qed.
Lemma point_subst W T V H K e t n k u s f : subst_formula f (point W T V H K e t n k u s)=
 point (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H)
 (subst_term f K) (subst_term f e) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f u) (subst_term f s).
Proof. unfold point,result;cbn [subst_formula];rewrite ArithmeticTermNodesProgram.fact_subst,!fact_subst,ArithmeticRawExponentBudget.result_subst;reflexivity. Qed.
Lemma at_rename W T V H K e t f : rename_formula f (at_code W T V H K e t)=
 at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f K) (rename_term f e) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T V H K e t f : subst_formula f (at_code W T V H K e t)=
 at_code (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f K) (subst_term f e) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V H K e t : inst t (property W T V H K e)=at_code W T V H K e t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V H K e f : rename_formula (lift_rename f) (property W T V H K e)=
 property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f K) (rename_term f e).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T V H K e : past (property W T V H K e)=
 before (property (shift_term W) (shift_term T) (shift_term V) (shift_term H) (shift_term K) (shift_term e)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T V H K e t n k u s (HP:derives G (at_code W T V H K e t))
 (HC:derives G (ArithmeticTermNodesProgram.fact V H t s))
 (HS:derives G (fact T (Succ W) Scope [n;t])) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e t)) : derives G (result K e s u).
Proof.
 pose (a:=fun z=>match z with 0=>s|1=>u|2=>k|_=>n end).
 assert (HB:forall z,z<4->derives G (Le (a z) (Add W V))).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold a;
 eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [t;s] 1 HC)|apply extend_left|
 apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF)|apply extend_right|
 apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 0 HF)|apply extend_right|
 apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 0 HS)|apply extend_right]. }
 pose proof (assigned 4 G (Add W V) _ a HB HP) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HC) HS) HF) HK) HE).
Defined.
Definition prior G W T V H K e t a n k u s (HP:derives G (before (property W T V H K e) t))
 (HD:derives G (Le (Succ a) t)) (HC:derives G (ArithmeticTermNodesProgram.fact V H a s))
 (HS:derives G (fact T (Succ W) Scope [n;a])) (HF:derives G (fact T (Succ W) Shift [k;a;u]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e a)) : derives G (result K e s u).
Proof. pose proof (use_row G _ t a HP HD) as D;rewrite property_inst in D;exact (use_at G W T V H K e a n k u s D HC HS HF HK HE). Defined.
End ArithmeticShiftCodeEnvelopeSyntax.
