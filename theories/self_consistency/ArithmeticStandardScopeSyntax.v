(** Bounded target-code induction for backward original scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
Module ArithmeticStandardScopeSyntax.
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
Definition point V S W U u n t j:=Imp (ArithmeticStandardProgram.fact V S n t j u)
 (Imp (fact U (Succ W) Scope [n;u]) (fact U (Succ W) Scope [n;t])).
Definition at_code V S W U u:=alls 3 V (point (up 3 V) (up 3 S) (up 3 W) (up 3 U) (up 3 u) (Var 2) (Var 1) (Var 0)).
Definition property V S W U:=at_code (shift_term V) (shift_term S) (shift_term W) (shift_term U) (Var 0).
Lemma point_bounded V S W U u n t j : bounded (point V S W U u n t j).
Proof. apply bounded_imp;[apply ArithmeticStandardProgram.fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma at_bounded V S W U u : bounded (at_code V S W U u).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V S W U u n t j f : rename_formula f (point V S W U u n t j)=
 point (rename_term f V) (rename_term f S) (rename_term f W) (rename_term f U) (rename_term f u) (rename_term f n) (rename_term f t) (rename_term f j).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticStandardProgram.fact_rename,!fact_rename;reflexivity. Qed.
Lemma point_subst V S W U u n t j f : subst_formula f (point V S W U u n t j)=
 point (subst_term f V) (subst_term f S) (subst_term f W) (subst_term f U) (subst_term f u) (subst_term f n) (subst_term f t) (subst_term f j).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticStandardProgram.fact_subst,!fact_subst;reflexivity. Qed.
Lemma at_rename V S W U u f : rename_formula f (at_code V S W U u)=
 at_code (rename_term f V) (rename_term f S) (rename_term f W) (rename_term f U) (rename_term f u).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V S W U u f : subst_formula f (at_code V S W U u)=
 at_code (subst_term f V) (subst_term f S) (subst_term f W) (subst_term f U) (subst_term f u).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V S W U u : inst u (property V S W U)=at_code V S W U u.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V S W U f : rename_formula (lift_rename f) (property V S W U)=
 property (rename_term f V) (rename_term f S) (rename_term f W) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V S W U : past (property V S W U)=before (property (shift_term V) (shift_term S) (shift_term W) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V S W U u n t j (HP:derives G (at_code V S W U u))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u))
 (HS:derives G (fact U (Succ W) Scope [n;u])) : derives G (fact U (Succ W) Scope [n;t]).
Proof.
 pose (a:=fun z=>match z with 0=>j|1=>t|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (a z) V)).
 { intros [|[|[|z]]] Hz;try lia;unfold a;apply reflects;
 [exact (field_bound G S (Succ V) Context [n;t;j;u] 2 HF)|exact (field_bound G S (Succ V) Context [n;t;j;u] 1 HF)|exact (field_bound G S (Succ V) Context [n;t;j;u] 0 HF)]. }
 pose proof (assigned 3 G V _ a HB HP) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HF) HS).
Defined.
Definition prior_value G V S W U u v (HP:derives G (before (property V S W U) u))
 (HV:derives G (Le (Succ v) u)) : derives G (at_code V S W U v).
Proof. pose proof (use_row G _ u v HP HV) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticStandardScopeSyntax.
Print Assumptions ArithmeticStandardScopeSyntax.use_at.
