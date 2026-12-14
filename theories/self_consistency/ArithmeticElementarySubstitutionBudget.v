(** Fixed-height bound for all substitution/readback carrier and witness capacities. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticReadbackCommonChain ArithmeticForwardState ArithmeticElementaryForwardSyntax
 ArithmeticElementaryForwardCapacity ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReadbackForwardSyntax ArithmeticElementaryReadbackForward ArithmeticSubstitutionReadbackSquare ArithmeticCountedModelBounds ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionSquareSyntax ArithmeticElementarySubstitutionSquare ArithmeticUniformSubstitutionReadback ArithmeticCommonStandardChain ArithmeticFiniteSetActions ArithmeticClauseAssignments ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionReadbackSyntax.
Module ArithmeticElementarySubstitutionBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.




Import ArithmeticElementarySubstitutionReadbackSyntax.ArithmeticElementarySubstitutionReadbackSyntax.
Lemma limit_subst f sigma : subst_term sigma (limit f)=limit (fun z=>subst_term sigma (f z)).
Proof. unfold limit,ArithmeticElementaryForwardCapacity.limit;rewrite ArithmeticTermTowerBounds.iterate_subst;cbn [subst_term];rewrite target_subst;reflexivity. Qed.
Lemma storage_subst f sigma : subst_term sigma (storage f)=storage (fun z=>subst_term sigma (f z)).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite target_subst;reflexivity. Qed.
Definition resource f:=Add (source f) (Add (target f) (Add (limit f) (storage f))).
Lemma resource_rename f rho : rename_term rho (resource f)=resource (fun z=>rename_term rho (f z)).
Proof. unfold resource;cbn [rename_term];rewrite source_rename,target_rename,limit_rename,storage_rename;reflexivity. Qed.
Lemma resource_subst f sigma : subst_term sigma (resource f)=resource (fun z=>subst_term sigma (f z)).
Proof. unfold resource;cbn [subst_term];rewrite source_subst,target_subst,limit_subst,storage_subst;reflexivity. Qed.
Definition data B0 V0 B1 V1 B2 V2 D z:term:=match z with
 |0=>B0|1=>V0|4=>B1|5=>V1|8=>B2|9=>V2|12=>D|_=>Zero end.
Definition budget B0 V0 B1 V1 B2 V2 D:=resource (data B0 V0 B1 V1 B2 V2 D).
Lemma budget_subst B0 V0 B1 V1 B2 V2 D sigma : subst_term sigma (budget B0 V0 B1 V1 B2 V2 D)=
 budget (subst_term sigma B0) (subst_term sigma V0) (subst_term sigma B1) (subst_term sigma V1) (subst_term sigma B2) (subst_term sigma V2) (subst_term sigma D).
Proof. unfold budget;rewrite resource_subst;reflexivity. Qed.
Lemma budget_fields f : resource f=budget (f 0) (f 1) (f 4) (f 5) (f 8) (f 9) (f 12).
Proof. reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height
 (budget (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6)).
Definition tower_bound G A B0 V0 B1 V1 B2 V2 D
 (H0:derives G (Le B0 A)) (H1:derives G (Le V0 A))
 (H2:derives G (Le B1 A)) (H3:derives G (Le V1 A))
 (H4:derives G (Le B2 A)) (H5:derives G (Le V2 A))
 (H6:derives G (Le D A)) : derives G
 (Le (budget B0 V0 B1 V1 B2 V2 D) (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof.
 pose (sigma:=fun z=>match z with 0=>B0|1=>V0|2=>B1|3=>V1|4=>B2|5=>V2|_=>D end).
 assert (HB:forall z,derives G (Le (sigma z) A)) by (intros [|[|[|[|[|[|z]]]]]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (budget (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6)) G sigma A HB) as HR.
 rewrite budget_subst in HR;exact HR.
Defined.
End ArithmeticElementarySubstitutionBudget.
Print Assumptions ArithmeticElementarySubstitutionBudget.tower_bound.
