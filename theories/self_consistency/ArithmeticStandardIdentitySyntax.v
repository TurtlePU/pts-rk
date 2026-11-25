(** Bounded original-term-code induction for counted standard identity. The
    premise is the ORIGINAL Scope fact, without a normalization certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
Module ArithmeticStandardIdentitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point W T V S t n:=Imp (fact T (Succ W) Scope [n;t]) (ArithmeticStandardProgram.fact V S n t Zero t).
Definition at_code W T V S t:=alls 1 W (point (up 1 W) (up 1 T) (up 1 V) (up 1 S) (up 1 t) (Var 0)).
Definition property W T V S:=at_code (shift_term W) (shift_term T) (shift_term V) (shift_term S) (Var 0).
Lemma point_bounded W T V S t n : bounded (point W T V S t n).
Proof. apply bounded_imp;[apply fact_bounded|apply ArithmeticStandardProgram.fact_bounded]. Qed.
Lemma at_bounded W T V S t : bounded (at_code W T V S t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T V S t n f : rename_formula f (point W T V S t n)=
 point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f S) (rename_term f t) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma point_subst W T V S t n f : subst_formula f (point W T V S t n)=
 point (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f S) (subst_term f t) (subst_term f n).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma at_rename W T V S t f : rename_formula f (at_code W T V S t)=
 at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f S) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T V S t f : subst_formula f (at_code W T V S t)=
 at_code (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f S) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V S t : inst t (property W T V S)=at_code W T V S t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V S f : rename_formula (lift_rename f) (property W T V S)=
 property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f S).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T V S : past (property W T V S)=
 before (property (shift_term W) (shift_term T) (shift_term V) (shift_term S)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T V S t n (HA:derives G (at_code W T V S t))
 (HF:derives G (fact T (Succ W) Scope [n;t])) : derives G (ArithmeticStandardProgram.fact V S n t Zero t).
Proof.
 pose (a:=fun _ : nat=>n).
 assert (HB:forall z,z<1->derives G (Le (a z) W)).
 { intros z Hz;unfold a;apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 0 HF). }
 pose proof (assigned 1 G W _ a HB HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ K HF).
Defined.
Definition prior_value G W T V S t a (HP:derives G (before (property W T V S) t))
 (HA:derives G (Le (Succ a) t)) : derives G (at_code W T V S a).
Proof. pose proof (use_row G _ t a HP HA) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticStandardIdentitySyntax.
Print Assumptions ArithmeticStandardIdentitySyntax.use_at.
Print Assumptions ArithmeticStandardIdentitySyntax.prior_value.
