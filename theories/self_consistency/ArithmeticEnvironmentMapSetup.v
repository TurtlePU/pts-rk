(** Fixed carriers for pointwise environment renaming. Source syntax and
    completion syntax are separate; recursive map construction reuses one table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticEnvironmentMapProgram ArithmeticInterchangeCarrier.
Module ArithmeticEnvironmentMapSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record parameters:=EnvironmentMapParameters {
  syntax_bound:term;
  worker_bound:term;
  completion_bound:term;
  map_bound:term;
  syntax_table:term;
  worker_table:term;
  completion_table:term;
  map_table:term
}.
Definition map_parameters (f:term->term) P:=EnvironmentMapParameters (f (syntax_bound P)) (f (worker_bound P)) (f (completion_bound P)) (f (map_bound P)) (f (syntax_table P)) (f (worker_table P)) (f (completion_table P)) (f (map_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [syntax_bound worker_bound completion_bound map_bound syntax_table worker_table completion_table map_table];repeat rewrite H;reflexivity. Qed.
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

Definition map_limit W:=ArithmeticEnvironmentMapProgram.query W W W.
Lemma map_limit_rename W f : rename_term f (map_limit W)=map_limit (rename_term f W).
Proof. unfold map_limit;rewrite ArithmeticEnvironmentMapProgram.query_rename;reflexivity. Qed.
Definition conditions P:=(And (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))) (And (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))) (And (model (completion_bound P) (completion_table P) (Succ (completion_bound P))) (And (ArithmeticEnvironmentMapProgram.model (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))) (And (Le (syntax_bound P) (completion_bound P)) (And (Le (ArithmeticInterchangeCarrier.limit (worker_bound P)) (completion_bound P)) (Le (map_limit (worker_bound P)) (map_bound P)))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite !model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentMapProgram.model_rename,ArithmeticInterchangeCarrier.limit_rename,map_limit_rename;reflexivity. Qed.
Definition original_model G P (H:derives G (conditions P)) : derives G (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. eapply and_left;exact H. Defined.
Definition worker_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition completion_model G P (H:derives G (conditions P)) : derives G (model (completion_bound P) (completion_table P) (Succ (completion_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition map_model G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentMapProgram.model (map_bound P) (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition syntax_capacity G P (H:derives G (conditions P)) : derives G (Le (syntax_bound P) (completion_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition completion_capacity G P (H:derives G (conditions P)) : derives G (Le (ArithmeticInterchangeCarrier.limit (worker_bound P)) (completion_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition map_capacity G P (H:derives G (conditions P)) : derives G (Le (map_limit (worker_bound P)) (map_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition mapped P k E F:=ArithmeticEnvironmentMapProgram.fact (map_table P) (Succ (map_bound P)) k E F.
Definition shifted P k a b:=fact (completion_table P) (Succ (completion_bound P)) Shift [k;a;b].
Definition envshift P E F:=fact (worker_table P) (Succ (worker_bound P)) ArithmeticCheckerProgram.Natural [E;F].
Lemma mapped_rename P k E F f : rename_formula f (mapped P k E F)=
  mapped (rename_parameters f P) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold mapped;rewrite ArithmeticEnvironmentMapProgram.fact_rename;reflexivity. Qed.
Lemma mapped_subst P k E F f : subst_formula f (mapped P k E F)=
  mapped (subst_parameters f P) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold mapped;rewrite ArithmeticEnvironmentMapProgram.fact_subst;reflexivity. Qed.
Lemma shifted_rename P k a b f : rename_formula f (shifted P k a b)=
  shifted (rename_parameters f P) (rename_term f k) (rename_term f a) (rename_term f b).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P k a b f : subst_formula f (shifted P k a b)=
  shifted (subst_parameters f P) (subst_term f k) (subst_term f a) (subst_term f b).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Lemma envshift_rename P E F f : rename_formula f (envshift P E F)=
  envshift (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold envshift;rewrite fact_rename;reflexivity. Qed.
Lemma envshift_subst P E F f : subst_formula f (envshift P E F)=
  envshift (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold envshift;rewrite fact_subst;reflexivity. Qed.
End ArithmeticEnvironmentMapSetup.
Print Assumptions ArithmeticEnvironmentMapSetup.conditions_rename.
