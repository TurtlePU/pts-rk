(** One fixed completion carrier for original Shifts between auxiliary
    offset outputs. Both finite models and the numerical cover remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticInterchangeCarrier.
Module ArithmeticOffsetShiftCoherenceSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=OffsetShiftCoherenceParameters {
 offset_bound:term;
 completion_bound:term;
 syntax_table:term;
 offset_table:term;
 completion_table:term
}.
Definition map_parameters (f:term->term) P:=OffsetShiftCoherenceParameters (f (offset_bound P)) (f (completion_bound P)) (f (syntax_table P)) (f (offset_table P)) (f (completion_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [offset_bound completion_bound syntax_table offset_table completion_table];repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=
  rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.

Definition conditions P:=And (model (offset_bound P) (syntax_table P) (Succ (offset_bound P)))
 (And (ArithmeticOffsetShiftProgram.model (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P)))
 (And (model (completion_bound P) (completion_table P) (Succ (completion_bound P)))
 (Le (ArithmeticInterchangeCarrier.limit (offset_bound P)) (completion_bound P)))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite !model_rename,ArithmeticOffsetShiftProgram.model_rename,ArithmeticInterchangeCarrier.limit_rename;reflexivity. Qed.
Definition original_model G P (H:derives G (conditions P)) : derives G (model (offset_bound P) (syntax_table P) (Succ (offset_bound P))).
Proof. eapply and_left;exact H. Defined.
Definition offset_model G P (H:derives G (conditions P)) : derives G (ArithmeticOffsetShiftProgram.model (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition completion_model G P (H:derives G (conditions P)) : derives G (model (completion_bound P) (completion_table P) (Succ (completion_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition completion_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticInterchangeCarrier.limit (offset_bound P)) (completion_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition renamed P k d t u:=ArithmeticOffsetShiftProgram.fact (offset_table P) (Succ (offset_bound P)) k d t u.
Definition shifted P k u v:=fact (completion_table P) (Succ (completion_bound P)) Shift [k;u;v].
Lemma renamed_rename P k d t u f : rename_formula f (renamed P k d t u)=renamed (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f t) (rename_term f u).
Proof. unfold renamed;rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma renamed_subst P k d t u f : subst_formula f (renamed P k d t u)=renamed (subst_parameters f P) (subst_term f k) (subst_term f d) (subst_term f t) (subst_term f u).
Proof. unfold renamed;rewrite ArithmeticOffsetShiftProgram.fact_subst;reflexivity. Qed.
Lemma shifted_rename P k u v f : rename_formula f (shifted P k u v)=shifted (rename_parameters f P) (rename_term f k) (rename_term f u) (rename_term f v).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P k u v f : subst_formula f (shifted P k u v)=shifted (subst_parameters f P) (subst_term f k) (subst_term f u) (subst_term f v).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
End ArithmeticOffsetShiftCoherenceSetup.
Print Assumptions ArithmeticOffsetShiftCoherenceSetup.conditions_rename.
