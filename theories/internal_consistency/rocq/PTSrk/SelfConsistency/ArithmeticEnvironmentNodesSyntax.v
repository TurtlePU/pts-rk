(** Joint bounded lookup and map induction for environment node witnesses. *)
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
Module ArithmeticEnvironmentNodesSyntax.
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
Definition get_point P E i v:=Imp (listed P E) (Imp (lookup P E i v) (entry P v)).
Definition map_point P E F:=Imp (listed P E) (Imp (mapped P E F) (listed P F)).
Definition get_at P E:=alls 2 (raw_bound P) (get_point (up_parameters 2 P) (up 2 E) (Var 1) (Var 0)).
Definition map_at P E:=alls 1 (raw_bound P) (map_point (up_parameters 1 P) (up 1 E) (Var 0)).
Definition at_code P E:=And (get_at P E) (map_at P E).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma get_point_bounded P E i v : bounded (get_point P E i v).
Proof. apply bounded_imp;[apply ArithmeticEnvironmentNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticRawReplacementProgram.fact_bounded|apply ArithmeticBoundedTermNodes.entry_bounded]]. Qed.
Lemma map_point_bounded P E F : bounded (map_point P E F).
Proof. apply bounded_imp;[apply ArithmeticEnvironmentNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticRawReplacementProgram.fact_bounded|apply ArithmeticEnvironmentNodesProgram.fact_bounded]]. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply bounded_and;apply alls_bounded;[apply get_point_bounded|apply map_point_bounded]. Qed.
Lemma get_point_rename P E i v f : rename_formula f (get_point P E i v)=
 get_point (rename_parameters f P) (rename_term f E) (rename_term f i) (rename_term f v).
Proof. unfold get_point;cbn [rename_formula];rewrite listed_rename,lookup_rename,entry_rename;reflexivity. Qed.
Lemma get_point_subst P E i v f : subst_formula f (get_point P E i v)=
 get_point (subst_parameters f P) (subst_term f E) (subst_term f i) (subst_term f v).
Proof. unfold get_point;cbn [subst_formula];rewrite listed_subst,lookup_subst,entry_subst;reflexivity. Qed.
Lemma map_point_rename P E F f : rename_formula f (map_point P E F)=
 map_point (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold map_point;cbn [rename_formula];rewrite !listed_rename,mapped_rename;reflexivity. Qed.
Lemma map_point_subst P E F f : subst_formula f (map_point P E F)=
 map_point (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold map_point;cbn [subst_formula];rewrite !listed_subst,mapped_subst;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (rename_parameters f P) (rename_term f E).
Proof. unfold at_code,get_at,map_at;cbn [rename_formula];rewrite !all_block_rename,get_point_rename,map_point_rename,!up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E f : subst_formula f (at_code P E)=at_code (subst_parameters f P) (subst_term f E).
Proof. unfold at_code,get_at,map_at;cbn [subst_formula];rewrite !ArithmeticUniversalBlocks.block_subst,get_point_subst,map_point_subst,!up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E D (HP:derives G (before (property P) E)) (HD:derives G (Le (Succ D) E)) : derives G (at_code P D).
Proof. pose proof (use_row G _ E D HP HD) as K;rewrite property_inst in K;exact K. Defined.
Definition use_get G P E i v (HP:derives G (at_code P E))
 (HL:derives G (listed P E)) (HG:derives G (lookup P E i v)) : derives G (entry P v).
Proof.
 pose (f:=fun z=>match z with 0=>v|_=>i end).
 assert (HB:forall z,z<2->derives G (Le (f z) (raw_bound P))).
 { intros [|[|z]] Hz;try lia;unfold f;apply reflects;
 [exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [E;i;v] 2 HG)|
 exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [E;i;v] 1 HG)]. }
 pose proof (assigned 2 G (raw_bound P) _ f HB (and_left _ _ _ HP)) as K;
 rewrite get_point_subst,parameters_assign,assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HL) HG).
Defined.
Definition use_map G P E F (HP:derives G (at_code P E))
 (HL:derives G (listed P E)) (HG:derives G (mapped P E F)) : derives G (listed P F).
Proof.
 pose (f:=fun _ : nat=>F).
 assert (HB:forall z,z<1->derives G (Le (f z) (raw_bound P))).
 { intros z Hz;unfold f;apply reflects;
 exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [E;F] 1 HG). }
 pose proof (assigned 1 G (raw_bound P) _ f HB (and_right _ _ _ HP)) as K;
 rewrite map_point_subst,parameters_assign,assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HL) HG).
Defined.
End ArithmeticEnvironmentNodesSyntax.
