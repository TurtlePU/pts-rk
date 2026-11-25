(** Shift transports the original structural count in the same finite graph.
    Only the output query capacity is a premise; recursive capacities follow
    from it. The arithmetic induction remains bounded. *)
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
Module ArithmeticShiftNodesSyntax.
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

Definition count := ArithmeticTermNodesProgram.fact.
Definition query := ArithmeticTermNodesProgram.query.
Definition point W T V H t k u s := Imp (count V H t s)
 (Imp (fact T (Succ W) Shift [k;t;u]) (Imp (Le (query u s) V) (count V H u s))).
Definition at_code W T V H t := alls 3 (Add W V)
 (point (up 3 W) (up 3 T) (up 3 V) (up 3 H) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property W T V H := at_code (shift_term W) (shift_term T) (shift_term V) (shift_term H) (Var 0).
Lemma point_bounded W T V H t k u s : bounded (point W T V H t k u s).
Proof. apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply ArithmeticTermNodesProgram.fact_bounded]]]. Qed.
Lemma at_bounded W T V H t : bounded (at_code W T V H t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T V H t k u s f : rename_formula f (point W T V H t k u s)=
 point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H)
 (rename_term f t) (rename_term f k) (rename_term f u) (rename_term f s).
Proof. unfold point,count,query,ArithmeticTermNodesProgram.query;cbn [rename_formula];rewrite !ArithmeticTermNodesProgram.fact_rename,fact_rename,invoke_rename;reflexivity. Qed.
Lemma point_subst W T V H t k u s f : subst_formula f (point W T V H t k u s)=
 point (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H)
 (subst_term f t) (subst_term f k) (subst_term f u) (subst_term f s).
Proof. unfold point,count,query,ArithmeticTermNodesProgram.query;cbn [subst_formula];rewrite !ArithmeticTermNodesProgram.fact_subst,fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_rename W T V H t f : rename_formula f (at_code W T V H t)=
 at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T V H t f : subst_formula f (at_code W T V H t)=
 at_code (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V H t : inst t (property W T V H)=at_code W T V H t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V H f : rename_formula (lift_rename f) (property W T V H)=
 property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T V H : past (property W T V H)=
 before (property (shift_term W) (shift_term T) (shift_term V) (shift_term H)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T V H t k u s (HA:derives G (at_code W T V H t))
 (HC:derives G (count V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HQ:derives G (Le (query u s) V)) : derives G (count V H u s).
Proof.
 pose (a:=fun z=>match z with 0=>s|1=>u|_=>k end).
 assert (HB:forall z,z<3->derives G (Le (a z) (Add W V))).
 { intros [|[|[|z]]] Hz;try lia;unfold a;
   eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [t;s] 1 HC)|apply extend_left|
   apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF)|apply extend_right|
   apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 3 G (Add W V) _ a HB HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K HC) HF) HQ).
Defined.
Definition prior G W T V H t a k u s (HP:derives G (before (property W T V H) t))
 (HL:derives G (Le (Succ a) t)) (HC:derives G (count V H a s))
 (HF:derives G (fact T (Succ W) Shift [k;a;u])) (HQ:derives G (Le (query u s) V)) :
 derives G (count V H u s).
Proof. pose proof (use_row G _ t a HP HL) as K;rewrite property_inst in K;exact (use_at G W T V H a k u s K HC HF HQ). Defined.
Definition query_equal G t s u r (HT:derives G (Eq t u)) (HS:derives G (Eq s r)) :
 derives G (Eq (query t s) (query u r)).
Proof. unfold query,ArithmeticTermNodesProgram.query.
 apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
 apply ArithmeticCallCongruence.pair_equal;[exact HT|].
 apply ArithmeticCallCongruence.pair_equal;[exact HS|apply eq_reflexivity]. Defined.
Definition query_monotone G t s u r (HT:derives G (Le t u)) (HS:derives G (Le s r)) :
 derives G (Le (query t s) (query u r)).
Proof. unfold query,ArithmeticTermNodesProgram.query.
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HT|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HS|apply reflexive]. Defined.
Definition first_query G q a b i j : derives G (Le (query a i) (query (binary (tag q) a b) (Succ (Add i j)))).
Proof. apply query_monotone;[apply forget_successor,first_bound|apply successor_right,extend_right]. Defined.
Definition second_query G q a b i j : derives G (Le (query b j) (query (binary (tag q) a b) (Succ (Add i j)))).
Proof. apply query_monotone;[apply forget_successor,second_bound|apply successor_right,extend_left]. Defined.
End ArithmeticShiftNodesSyntax.
