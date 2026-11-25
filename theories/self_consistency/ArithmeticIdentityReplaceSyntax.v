(** Bounded source-code induction for construction of identity replacement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticReadbackImageSyntax ArithmeticHereditaryProgram ArithmeticIdentityWorkerBounds ArithmeticIdentityReplaceSetup.
Module ArithmeticIdentityReplaceSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup.
Definition normal q P n t:=fact (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (normal_op q)) [n;t].
Definition identity P n E:=fact (source_table P) (Succ (syntax_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [n;E].
Definition result P r n E t:=fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;E;t;t].
Lemma normal_rename q P n t f : rename_formula f (normal q P n t)=normal q (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. destruct P;unfold normal,rename_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table];rewrite fact_rename;reflexivity. Qed.
Lemma identity_rename P n E f : rename_formula f (identity P n E)=identity (rename_parameters f P) (rename_term f n) (rename_term f E).
Proof. destruct P;unfold identity,rename_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table];rewrite fact_rename;reflexivity. Qed.
Lemma result_rename P r n E t f : rename_formula f (result P r n E t)=result (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f t).
Proof. destruct P;unfold result,rename_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table];rewrite fact_rename;reflexivity. Qed.
Definition point q P r n E t:=Imp (normal q P n t) (Imp (identity P n E) (result P r n E t)).
Definition at_code q P t:=alls 3 (syntax_bound P) (point q (up_parameters 3 P) (Var 2) (Var 1) (Var 0) (up 3 t)).
Definition joint P t:=And (at_code false P t) (at_code true P t).
Definition property P:=joint (rename_parameters S P) (Var 0).
Lemma point_bounded q P r n E t : bounded (point q P r n E t).
Proof. unfold point;apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma at_bounded q P t : bounded (at_code q P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma joint_bounded P t : bounded (joint P t).
Proof. apply bounded_and;apply at_bounded. Qed.
Lemma point_rename q P r n E t f : rename_formula f (point q P r n E t)=
  point q (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f t).
Proof. destruct P;unfold point,normal,identity,result,rename_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst q P r n E t s : subst_formula s (point q P r n E t)=
  point q (subst_parameters s P) (subst_term s r) (subst_term s n) (subst_term s E) (subst_term s t).
Proof. destruct P;unfold point,normal,identity,result,subst_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename q P t f : rename_formula f (at_code q P t)=at_code q (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst q P t s : subst_formula s (at_code q P t)=at_code q (subst_parameters s P) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma joint_rename P t f : rename_formula f (joint P t)=joint (rename_parameters f P) (rename_term f t).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst P t s : subst_formula s (joint P t)=joint (subst_parameters s P) (subst_term s t).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=joint P t.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite joint_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition before_equal G P t u (HE:derives G (Eq t u)) (HP:derives G (before (property P) t)) :
  derives G (before (property P) u).
Proof. pose proof (eq_subst G t u (past (property P))) as D;rewrite !past_inst in D;exact (D HE HP). Defined.
Definition normal_source_bound G P (HM:derives G (conditions P)) : derives G (Le (normal_bound P) (syntax_bound P)).
Proof. eapply transitive;[apply ArithmeticIdentityWorkerBounds.carrier|exact (identity_capacity G P HM)]. Defined.
Definition use_at G q P r n E t (HM:derives G (conditions P)) (HP:derives G (at_code q P t))
  (HR:derives G (Le r (syntax_bound P))) (HN:derives G (normal q P n t)) (HI:derives G (identity P n E)) :
  derives G (result P r n E t).
Proof.
  pose (a:=fun j=>match j with 0=>E|1=>n|_=>r end).
  assert (HA:forall j,j<3->derives G (Le (a j) (syntax_bound P))).
  { intros [|[|[|j]]] Hj;try lia;unfold a.
    - apply reflects;exact (field_bound G (source_table P) (Succ (syntax_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [n;E] 1 HI).
    - eapply transitive;[apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (normal_op q)) [n;t] 0 HN)|exact (normal_source_bound G P HM)].
    - exact HR. }
  pose proof (assigned 3 G (syntax_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HN) HI).
Defined.
Definition prior_value G q P t a (HP:derives G (before (property P) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code q P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;destruct q;[exact (and_right _ _ _ H)|exact (and_left _ _ _ H)]. Defined.
End ArithmeticIdentityReplaceSyntax.
Print Assumptions ArithmeticIdentityReplaceSyntax.use_at.
