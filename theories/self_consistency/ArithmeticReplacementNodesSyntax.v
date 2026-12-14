(** Actual raw replacement has a multiplicative structural-node budget. The fixed target graph capacity and its guard are retained in the bounded induction. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation ArithmeticProductComparison ArithmeticReadbackMassLinear ArithmeticReplacementNodeAssembly.
Module ArithmeticReplacementNodesSyntax.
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

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.
Definition count P t a:=ArithmeticTermNodesProgram.fact (node_bound P) (node_table P) t a.
Definition replacement P n E t u:=ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Replace [n;E;t;u].
Definition result P a u:=ArithmeticBoundedTermNodes.entry (node_bound P) (node_table P) (Mul a (entry_bound P)) u.
Definition capacity P K:=Le (ArithmeticTermNodesProgram.query (raw_bound P) K) (node_bound P).
Lemma count_rename P t a f : rename_formula f (count P t a)=count (rename_parameters f P) (rename_term f t) (rename_term f a).
Proof. unfold count;rewrite ArithmeticTermNodesProgram.fact_rename;reflexivity. Qed.
Lemma count_subst P t a f : subst_formula f (count P t a)=count (subst_parameters f P) (subst_term f t) (subst_term f a).
Proof. unfold count;rewrite ArithmeticTermNodesProgram.fact_subst;reflexivity. Qed.
Lemma replacement_rename P n E t u f : rename_formula f (replacement P n E t u)=replacement (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f u).
Proof. unfold replacement;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma replacement_subst P n E t u f : subst_formula f (replacement P n E t u)=replacement (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f u).
Proof. unfold replacement;rewrite ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Lemma result_rename P a u f : rename_formula f (result P a u)=result (rename_parameters f P) (rename_term f a) (rename_term f u).
Proof. unfold result;rewrite ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Lemma result_subst P a u f : subst_formula f (result P a u)=result (subst_parameters f P) (subst_term f a) (subst_term f u).
Proof. unfold result;rewrite ArithmeticBoundedTermNodes.entry_subst;reflexivity. Qed.
Lemma capacity_rename P K f : rename_formula f (capacity P K)=capacity (rename_parameters f P) (rename_term f K).
Proof. unfold capacity,ArithmeticTermNodesProgram.query;cbn [rename_formula];rewrite invoke_rename;reflexivity. Qed.
Lemma capacity_subst P K f : subst_formula f (capacity P K)=capacity (subst_parameters f P) (subst_term f K).
Proof. unfold capacity,ArithmeticTermNodesProgram.query;cbn [subst_formula];rewrite invoke_subst;reflexivity. Qed.
Definition result_count G P a b u (EQ:derives G (Eq a b)) (HR:derives G (result P a u)) : derives G (result P b u).
Proof. eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[apply multiplication_left;exact EQ|apply reflexive]|exact HR]. Defined.
Definition result_output G P a u v (EQ:derives G (Eq u v)) (HR:derives G (result P a u)) : derives G (result P a v).
Proof. exact (ArithmeticBoundedTermNodes.transport G _ _ _ u v EQ HR). Defined.
Definition output_head G P K a u (HC:derives G (capacity P K))
 (HU:derives G (Le u (raw_bound P))) (HA:derives G (Le (Mul a (entry_bound P)) K)) :
 derives G (Le (ArithmeticTermNodesProgram.query u (Mul a (entry_bound P))) (node_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[exact HU|exact HA]|exact HC]. Defined.
Definition child_guard G P K a b (HL:derives G (Le b a)) (HB:derives G (Le (Mul a (entry_bound P)) K)) :
 derives G (Le (Mul b (entry_bound P)) K).
Proof. eapply transitive;[apply ArithmeticProductComparison.left_monotone;exact HL|exact HB]. Defined.
Definition point P K t n E u a:=Imp (listed P E) (Imp (count P t a)
 (Imp (replacement P n E t u) (Imp (Le (Mul a (entry_bound P)) K) (result P a u)))).
Definition range P:=Add (raw_bound P) (node_bound P).
Definition at_code P K t:=alls 4 (range P)
 (point (up_parameters 4 P) (up 4 K) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P K:=at_code (rename_parameters Datatypes.S P) (shift_term K) (Var 0).
Lemma point_bounded P K t n E u a : bounded (point P K t n E u a).
Proof. apply bounded_imp;[apply ArithmeticEnvironmentNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticRawReplacementProgram.fact_bounded|apply bounded_imp;[constructor|apply ArithmeticBoundedTermNodes.entry_bounded]]]]. Qed.
Lemma at_bounded P K t : bounded (at_code P K t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P K t n E u a f : rename_formula f (point P K t n E u a)=
 point (rename_parameters f P) (rename_term f K) (rename_term f t) (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f a).
Proof. unfold point;cbn [rename_formula rename_term];rewrite listed_rename,count_rename,replacement_rename,result_rename;reflexivity. Qed.
Lemma point_subst P K t n E u a f : subst_formula f (point P K t n E u a)=
 point (subst_parameters f P) (subst_term f K) (subst_term f t) (subst_term f n) (subst_term f E) (subst_term f u) (subst_term f a).
Proof. unfold point;cbn [subst_formula subst_term];rewrite listed_subst,count_subst,replacement_subst,result_subst;reflexivity. Qed.
Lemma at_rename P K t f : rename_formula f (at_code P K t)=at_code (rename_parameters f P) (rename_term f K) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P K t f : subst_formula f (at_code P K t)=at_code (subst_parameters f P) (subst_term f K) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P K t : inst t (property P K)=at_code P K t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P K f : rename_formula (lift_rename f) (property P K)=property (rename_parameters f P) (rename_term f K).
Proof. unfold property;rewrite at_rename,parameters_shift,rename_shift;reflexivity. Qed.
Lemma past_property P K : past (property P K)=before (property (rename_parameters Datatypes.S P) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P K t v (HP:derives G (before (property P K) t)) (HL:derives G (Le (Succ v) t)) : derives G (at_code P K v).
Proof. pose proof (use_row G _ t v HP HL) as D;rewrite property_inst in D;exact D. Defined.
Definition use_at G P K t n E u a (HP:derives G (at_code P K t))
 (HL:derives G (listed P E)) (HN:derives G (count P t a))
 (HF:derives G (replacement P n E t u)) (HB:derives G (Le (Mul a (entry_bound P)) K)) : derives G (result P a u).
Proof.
 pose (f:=fun z=>match z with 0=>a|1=>u|2=>E|_=>n end).
 assert (BW:forall z,z<4->derives G (Le (f z) (range P))).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold f,range.
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (node_table P) (Succ (node_bound P)) Context [t;a] 1 HN)|apply extend_left].
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;u] 3 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;u] 1 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 4 G (range P) _ f BW HP) as D;rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HL) HN) HF) HB).
Defined.
End ArithmeticReplacementNodesSyntax.
