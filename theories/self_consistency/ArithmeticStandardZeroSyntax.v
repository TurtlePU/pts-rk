(** Bounded output-code induction for zero counted standard reduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
Module ArithmeticStandardZeroSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point V S u n t:=Imp (ArithmeticStandardProgram.fact V S n t Zero u) (Eq t u).
Definition at_code V S u:=alls 2 V (point (up 2 V) (up 2 S) (up 2 u) (Var 1) (Var 0)).
Definition property V S:=at_code (shift_term V) (shift_term S) (Var 0).
Lemma point_bounded V S u n t : bounded (point V S u n t).
Proof. apply bounded_imp;[apply ArithmeticStandardProgram.fact_bounded|constructor]. Qed.
Lemma at_bounded V S u : bounded (at_code V S u).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V S u n t f : rename_formula f (point V S u n t)=
 point (rename_term f V) (rename_term f S) (rename_term f u) (rename_term f n) (rename_term f t).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma point_subst V S u n t f : subst_formula f (point V S u n t)=
 point (subst_term f V) (subst_term f S) (subst_term f u) (subst_term f n) (subst_term f t).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma at_rename V S u f : rename_formula f (at_code V S u)=
 at_code (rename_term f V) (rename_term f S) (rename_term f u).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V S u f : subst_formula f (at_code V S u)=
 at_code (subst_term f V) (subst_term f S) (subst_term f u).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V S u : inst u (property V S)=at_code V S u.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V S f : rename_formula (lift_rename f) (property V S)=
 property (rename_term f V) (rename_term f S).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V S : past (property V S)=before (property (shift_term V) (shift_term S)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V S u n t (HP:derives G (at_code V S u))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t Zero u)) : derives G (Eq t u).
Proof.
 pose (a:=fun z=>match z with 0=>t|_=>n end).
 assert (HB:forall z,z<2->derives G (Le (a z) V)).
 { intros [|[|z]] Hz;try lia;unfold a;apply reflects;
 [exact (field_bound G S (Succ V) Context [n;t;Zero;u] 1 HF)|exact (field_bound G S (Succ V) Context [n;t;Zero;u] 0 HF)]. }
 pose proof (assigned 2 G V _ a HB HP) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ K HF).
Defined.
Definition prior_value G V S u v (HP:derives G (before (property V S) u))
 (HV:derives G (Le (Succ v) u)) : derives G (at_code V S v).
Proof. pose proof (use_row G _ u v HP HV) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticStandardZeroSyntax.
Print Assumptions ArithmeticStandardZeroSyntax.use_at.
