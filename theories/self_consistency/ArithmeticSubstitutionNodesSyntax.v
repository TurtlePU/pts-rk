(** A bounded product-count invariant for the ORIGINAL Substitute relation. The changing replacement argument retains its exact node count under binder lifting. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
Module ArithmeticSubstitutionNodesSyntax.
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

Definition result V H s b u:=ArithmeticBoundedTermNodes.entry V H (Mul s b) u.
Definition capacity W V K:=Le (query W K) V.
Definition point W T V H K t k a u s b:=Imp (count V H t s) (Imp (count V H a b)
 (Imp (fact T (Succ W) Substitute [k;a;t;u]) (Imp (Le (Mul s b) K) (result V H s b u)))).
Definition at_code W T V H K t:=ArithmeticBoundedQuantifierBlocks.alls 5 (Add W V)
 (point (up 5 W) (up 5 T) (up 5 V) (up 5 H) (up 5 K) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W T V H K:=at_code (shift_term W) (shift_term T) (shift_term V) (shift_term H) (shift_term K) (Var 0).
Lemma result_bounded V H s b u : bounded (result V H s b u).
Proof. apply ArithmeticBoundedTermNodes.entry_bounded. Qed.
Lemma result_rename V H s b u f : rename_formula f (result V H s b u)=result (rename_term f V) (rename_term f H) (rename_term f s) (rename_term f b) (rename_term f u).
Proof. unfold result;rewrite ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Lemma capacity_rename W V K f : rename_formula f (capacity W V K)=capacity (rename_term f W) (rename_term f V) (rename_term f K).
Proof. unfold capacity,query,ArithmeticTermNodesProgram.query;cbn [rename_formula];rewrite invoke_rename;reflexivity. Qed.
Lemma result_subst V H s b u f : subst_formula f (result V H s b u)=result (subst_term f V) (subst_term f H) (subst_term f s) (subst_term f b) (subst_term f u).
Proof. unfold result;rewrite ArithmeticBoundedTermNodes.entry_subst;reflexivity. Qed.
Lemma capacity_subst W V K f : subst_formula f (capacity W V K)=capacity (subst_term f W) (subst_term f V) (subst_term f K).
Proof. unfold capacity,query,ArithmeticTermNodesProgram.query;cbn [subst_formula];rewrite invoke_subst;reflexivity. Qed.
Lemma point_bounded W T V H K t k a u s b : bounded (point W T V H K t k a u s b).
Proof. apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply result_bounded]]]]. Qed.
Lemma at_bounded W T V H K t : bounded (at_code W T V H K t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T V H K t k a u s b f : rename_formula f (point W T V H K t k a u s b)=point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f K) (rename_term f t) (rename_term f k) (rename_term f a) (rename_term f u) (rename_term f s) (rename_term f b).
Proof. unfold point,count;cbn [rename_formula rename_term];rewrite !ArithmeticTermNodesProgram.fact_rename,fact_rename,result_rename;reflexivity. Qed.
Lemma at_rename W T V H K t f : rename_formula f (at_code W T V H K t)=at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f K) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst W T V H K t k a u s b f : subst_formula f (point W T V H K t k a u s b)=point (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f K) (subst_term f t) (subst_term f k) (subst_term f a) (subst_term f u) (subst_term f s) (subst_term f b).
Proof. unfold point,count;cbn [subst_formula subst_term];rewrite !ArithmeticTermNodesProgram.fact_subst,fact_subst,result_subst;reflexivity. Qed.
Lemma at_subst W T V H K t f : subst_formula f (at_code W T V H K t)=at_code (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f K) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V H K t : inst t (property W T V H K)=at_code W T V H K t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V H K f : rename_formula (lift_rename f) (property W T V H K)=
 property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f K).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T V H K : past (property W T V H K)=
 before (property (shift_term W) (shift_term T) (shift_term V) (shift_term H) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T V H K t k a u s b (HA:derives G (at_code W T V H K t))
 (HT:derives G (count V H t s)) (HB:derives G (count V H a b))
 (HF:derives G (fact T (Succ W) Substitute [k;a;t;u])) (HK:derives G (Le (Mul s b) K)) :
 derives G (result V H s b u).
Proof.
 pose (f:=fun z=>match z with 0=>b|1=>s|2=>u|3=>a|_=>k end).
 assert (BW:forall z,z<5->derives G (Le (f z) (Add W V))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold f.
 - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [a;b] 1 HB)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [t;s] 1 HT)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ W) Substitute [k;a;t;u] 3 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ W) Substitute [k;a;t;u] 1 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ W) Substitute [k;a;t;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 5 G (Add W V) _ f BW HA) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HT) HB) HF) HK).
Defined.
Definition prior G W T V H K t v k a u s b (HP:derives G (before (property W T V H K) t))
 (HL:derives G (Le (Succ v) t)) (HT:derives G (count V H v s)) (HB:derives G (count V H a b))
 (HF:derives G (fact T (Succ W) Substitute [k;a;v;u])) (HK:derives G (Le (Mul s b) K)) :
 derives G (result V H s b u).
Proof. pose proof (use_row G _ t v HP HL) as D;rewrite property_inst in D;exact (use_at G W T V H K v k a u s b D HT HB HF HK). Defined.
Definition output_head G W V K t s b (HQ:derives G (capacity W V K))
 (HT:derives G (Le t W)) (HK:derives G (Le (Mul s b) K)) : derives G (Le (query t (Mul s b)) V).
Proof. eapply transitive;[apply query_monotone;[exact HT|exact HK]|exact HQ]. Defined.
Definition child_guard G K s i b (HI:derives G (Le i s)) (HK:derives G (Le (Mul s b) K)) : derives G (Le (Mul i b) K).
Proof. eapply transitive;[apply ArithmeticProductComparison.left_monotone;exact HI|exact HK]. Defined.
Definition result_count G V H s d b t (EQ:derives G (Eq s d)) (HR:derives G (result V H s b t)) : derives G (result V H d b t).
Proof. eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[apply multiplication_left;exact EQ|apply reflexive]|exact HR]. Defined.
Definition result_output G V H s b t u (EQ:derives G (Eq t u)) (HR:derives G (result V H s b t)) : derives G (result V H s b u).
Proof. exact (ArithmeticBoundedTermNodes.transport G V H _ t u EQ HR). Defined.

End ArithmeticSubstitutionNodesSyntax.
