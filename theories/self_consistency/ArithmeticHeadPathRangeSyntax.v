(** A bounded range invariant for the literal counted head-path relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
Module ArithmeticHeadPathRangeSyntax.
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
Definition point V H N j n t u:=Imp (ArithmeticHeadPathProgram.fact V H n t j u) (Imp (Le t N) (Le u N)).
Definition at_code V H N j:=alls 3 V (point (up 3 V) (up 3 H) (up 3 N) (up 3 j) (Var 2) (Var 1) (Var 0)).
Definition property V H N:=at_code (shift_term V) (shift_term H) (shift_term N) (Var 0).
Lemma point_bounded V H N j n t u : bounded (point V H N j n t u).
Proof. apply bounded_imp;[apply ArithmeticHeadPathProgram.fact_bounded|apply bounded_imp;constructor]. Qed.
Lemma at_bounded V H N j : bounded (at_code V H N j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V H N j n t u f : rename_formula f (point V H N j n t u)=
 point (rename_term f V) (rename_term f H) (rename_term f N) (rename_term f j) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.fact_rename;reflexivity. Qed.
Lemma point_subst V H N j n t u f : subst_formula f (point V H N j n t u)=
 point (subst_term f V) (subst_term f H) (subst_term f N) (subst_term f j) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.fact_subst;reflexivity. Qed.
Lemma at_rename V H N j f : rename_formula f (at_code V H N j)=
 at_code (rename_term f V) (rename_term f H) (rename_term f N) (rename_term f j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V H N j f : subst_formula f (at_code V H N j)=
 at_code (subst_term f V) (subst_term f H) (subst_term f N) (subst_term f j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V H N j : inst j (property V H N)=at_code V H N j.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V H N f : rename_formula (lift_rename f) (property V H N)=
 property (rename_term f V) (rename_term f H) (rename_term f N).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V H N : past (property V H N)=
 before (property (shift_term V) (shift_term H) (shift_term N)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V H N j n t u (HA:derives G (at_code V H N j))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) (HT:derives G (Le t N)) : derives G (Le u N).
Proof.
 pose (a:=fun z=>match z with 0=>u|1=>t|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (a z) V)).
 { intros [|[|[|z]]] Hz;try lia;unfold a;apply reflects;
   [exact (field_bound G H (Succ V) Context [n;t;j;u] 3 HF)|
    exact (field_bound G H (Succ V) Context [n;t;j;u] 1 HF)|
    exact (field_bound G H (Succ V) Context [n;t;j;u] 0 HF)]. }
 pose proof (assigned 3 G V _ a HB HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HF) HT).
Defined.
Definition prior_value G V H N j i (HP:derives G (before (property V H N) j))
 (HI:derives G (Le (Succ i) j)) : derives G (at_code V H N i).
Proof. pose proof (use_row G _ j i HP HI) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticHeadPathRangeSyntax.
Print Assumptions ArithmeticHeadPathRangeSyntax.use_at.
