(** A bounded invariant for the existing iterated environment representation.
    It retains a root code envelope and counts lifts against SOURCE arity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax
 ArithmeticIteratedEnvironmentZero ArithmeticWorkerEnvironmentState.
Module ArithmeticSourceDepthState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticWitnessAssignments.ArithmeticWitnessAssignments ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax.
Definition witness_bound P:=Add (base_bound P) (source_bound P).
Definition point P e k F d h l E:=And (Le d (base_bound P))
 (And (Le d (Succ k)) (And (envelope e E) (And (source_scoped P h l E) (represented P d E F)))).
Definition state P e k F:=exists_block 4 (witness_bound P)
 (point (up_parameters 4 P) (up 4 e) (up 4 k) (up 4 F) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P e k F d h l E : bounded (point P e k F d h l E).
Proof. apply bounded_and;[constructor|apply bounded_and;[constructor|apply bounded_and;[constructor|
 apply bounded_and;[apply ArithmeticCheckerFacts.ArithmeticCheckerFacts.fact_bounded|apply represented_bounded]]]]. Qed.
Lemma state_bounded P e k F : bounded (state P e k F).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P e k F d h l E f : rename_formula f (point P e k F d h l E)=point
 (rename_parameters f P) (rename_term f e) (rename_term f k) (rename_term f F)
 (rename_term f d) (rename_term f h) (rename_term f l) (rename_term f E).
Proof. unfold point;cbn [rename_formula rename_term];rewrite envelope_rename,source_scoped_rename,represented_rename;reflexivity. Qed.
Lemma point_subst P e k F d h l E f : subst_formula f (point P e k F d h l E)=point
 (subst_parameters f P) (subst_term f e) (subst_term f k) (subst_term f F)
 (subst_term f d) (subst_term f h) (subst_term f l) (subst_term f E).
Proof. unfold point,envelope;cbn [subst_formula subst_term];rewrite source_scoped_subst,represented_subst;reflexivity. Qed.
Lemma state_rename P e k F f : rename_formula f (state P e k F)=state
 (rename_parameters f P) (rename_term f e) (rename_term f k) (rename_term f F).
Proof. unfold state;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma state_subst P e k F f : subst_formula f (state P e k F)=state
 (subst_parameters f P) (subst_term f e) (subst_term f k) (subst_term f F).
Proof. unfold state;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Definition introduce G P e k F d h l E (BD:derives G (Le d (base_bound P)))
 (DK:derives G (Le d (Succ k))) (HE:derives G (envelope e E))
 (SE:derives G (source_scoped P h l E)) (RF:derives G (represented P d E F)) : derives G (state P e k F).
Proof.
 unfold state;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun z=>match z with 0=>E|1=>l|2=>h|_=>d end)).
 - intros [|[|[|[|i]]]] Hi;try lia;unfold witness_bound;
   [eapply transitive;[exact (ArithmeticWorkerEnvironmentState.source_field G P h l E 2 SE)|apply extend_left]|
    eapply transitive;[exact (ArithmeticWorkerEnvironmentState.source_field G P h l E 1 SE)|apply extend_left]|
    eapply transitive;[exact (ArithmeticWorkerEnvironmentState.source_field G P h l E 0 SE)|apply extend_left]|
    eapply transitive;[exact BD|apply extend_right]].
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];
   apply and_intro;[exact BD|apply and_intro;[exact DK|apply and_intro;[exact HE|apply and_intro;assumption]]].
Defined.
Definition seed G P e k n l E (MP:derives G (conditions P))
 (SE:derives G (source_scoped P n l E)) (HE:derives G (envelope e E)) : derives G (state P e k E).
Proof. eapply introduce;[apply zero|apply zero|exact HE|exact SE|
 exact (ArithmeticIteratedEnvironmentZero.zero_fact G P n l E MP SE)]. Defined.
End ArithmeticSourceDepthState.
Print Assumptions ArithmeticSourceDepthState.state_bounded.
Print Assumptions ArithmeticSourceDepthState.introduce.
Print Assumptions ArithmeticSourceDepthState.seed.
