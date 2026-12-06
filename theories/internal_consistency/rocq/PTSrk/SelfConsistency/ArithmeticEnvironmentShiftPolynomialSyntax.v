(** Bounded source-code induction for every accepted original EnvShift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticPairSquaring.
Module ArithmeticEnvironmentShiftPolynomialSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticPairSquaring.ArithmeticPairSquaring.
Definition point W T E F:=Imp (fact T (Succ W) (slot EnvShift) [E;F]) (Le F (square E)).
Definition at_code W T E:=alls 1 W (point (up 1 W) (up 1 T) (up 1 E) (Var 0)).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded W T E F : bounded (point W T E F).
Proof. apply bounded_imp;[apply fact_bounded|constructor]. Qed.
Lemma point_rename W T E F f : rename_formula f (point W T E F)=
 point (rename_term f W) (rename_term f T) (rename_term f E) (rename_term f F).
Proof. unfold point,square;cbn [rename_formula rename_term];rewrite fact_rename;reflexivity. Qed.
Lemma point_subst W T E F f : subst_formula f (point W T E F)=
 point (subst_term f W) (subst_term f T) (subst_term f E) (subst_term f F).
Proof. unfold point,square;cbn [subst_formula subst_term];rewrite fact_subst;reflexivity. Qed.
Lemma at_bounded W T E : bounded (at_code W T E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W T E f : rename_formula f (at_code W T E)=at_code (rename_term f W) (rename_term f T) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst W T E f : subst_formula f (at_code W T E)=at_code (subst_term f W) (subst_term f T) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst W T E : inst E (property W T)=at_code W T E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T E F (HP:derives G (at_code W T E))
 (HF:derives G (fact T (Succ W) (slot EnvShift) [E;F])) : derives G (Le F (square E)).
Proof.
 pose (s:=fun _ : nat=>F).
 assert (HB:forall z,z<1->derives G (Le (s z) W)).
 { intros z Hz;unfold s;apply reflects;exact (field_bound G T (Succ W) (slot EnvShift) [E;F] 1 HF). }
 pose proof (assigned 1 G W _ s HB HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
Definition prior_value G W T E a (HP:derives G (before (property W T) E))
 (HA:derives G (Le (Succ a) E)) : derives G (at_code W T a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticEnvironmentShiftPolynomialSyntax.
Print Assumptions ArithmeticEnvironmentShiftPolynomialSyntax.use_at.
