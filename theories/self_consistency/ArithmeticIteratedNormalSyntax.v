(** Normality of the existing bounded-depth environment representation in one
    fixed destination model; neither representation nor worker rules change. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalEnvironmentConstructors
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentZero
 ArithmeticIteratedEnvironmentConstruction ArithmeticIteratedEnvironmentSuccessorSyntax
 ArithmeticIteratedEnvironmentSuccessor ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticIteratedNormalSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Definition covers P N:=And (Le (completion_bound P) (ArithmeticHereditaryNormalSetup.syntax_bound N))
 (And (Le (target_bound P) (ArithmeticHereditaryNormalSetup.worker_bound N))
 (Le (append_bound P) (ArithmeticHereditaryNormalSetup.worker_bound N))).
Lemma covers_rename P N f : rename_formula f (covers P N)=covers
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f N).
Proof. reflexivity. Qed.
Lemma covers_subst P N f : subst_formula f (covers P N)=covers
 (subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f N).
Proof. reflexivity. Qed.
Definition row P N n E d H:=Imp (represented P d E H) (environment N (Add n d) H).
Definition at_depth P N n E d:=BAll (append_bound P)
 (row (rename_parameters S P) (ArithmeticHereditaryNormalSetup.rename_parameters S N)
 (shift_term n) (shift_term E) (shift_term d) (Var 0)).
Definition property P N n E:=Imp (Le (Var 0) (shift_term (base_bound P)))
 (at_depth (rename_parameters S P) (ArithmeticHereditaryNormalSetup.rename_parameters S N)
 (shift_term n) (shift_term E) (Var 0)).
Lemma row_bounded P N n E d H : bounded (row P N n E d H).
Proof. apply bounded_imp;[apply represented_bounded|apply environment_bounded]. Qed.
Lemma at_bounded P N n E d : bounded (at_depth P N n E d).
Proof. apply bounded_all,row_bounded. Qed.
Lemma property_bounded P N n E : bounded (property P N n E).
Proof. apply bounded_imp;[constructor|apply at_bounded]. Qed.
Lemma row_rename P N n E d H f : rename_formula f (row P N n E d H)=row
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f N)
 (rename_term f n) (rename_term f E) (rename_term f d) (rename_term f H).
Proof. unfold row;cbn [rename_formula];rewrite represented_rename,environment_rename;reflexivity. Qed.
Lemma row_subst P N n E d H f : subst_formula f (row P N n E d H)=row
 (subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f N)
 (subst_term f n) (subst_term f E) (subst_term f d) (subst_term f H).
Proof. unfold row;cbn [subst_formula];rewrite represented_subst,environment_subst;reflexivity. Qed.
Lemma at_rename P N n E d f : rename_formula f (at_depth P N n E d)=at_depth
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f N)
 (rename_term f n) (rename_term f E) (rename_term f d).
Proof. unfold at_depth,BAll;cbn [rename_formula];rewrite row_rename,!rename_shift,
 parameters_shift,ArithmeticHereditaryNormalSetup.parameters_shift;reflexivity. Qed.
Lemma normal_parameters_lift N f : ArithmeticHereditaryNormalSetup.subst_parameters (lift_subst f)
 (ArithmeticHereditaryNormalSetup.rename_parameters S N)=ArithmeticHereditaryNormalSetup.rename_parameters S
 (ArithmeticHereditaryNormalSetup.subst_parameters f N).
Proof. unfold ArithmeticHereditaryNormalSetup.subst_parameters,ArithmeticHereditaryNormalSetup.rename_parameters;
 rewrite !ArithmeticHereditaryNormalSetup.map_parameters_compose;
 apply ArithmeticHereditaryNormalSetup.map_parameters_ext;intro t;apply lift_shift. Qed.
Lemma at_subst P N n E d f : subst_formula f (at_depth P N n E d)=at_depth
 (subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f N)
 (subst_term f n) (subst_term f E) (subst_term f d).
Proof. unfold at_depth,BAll;cbn [subst_formula];rewrite row_subst,!lift_shift,
 parameters_lift,normal_parameters_lift;reflexivity. Qed.
Lemma property_inst P N n E d : inst d (property P N n E)=Imp (Le d (base_bound P)) (at_depth P N n E d).
Proof. unfold property,inst;cbn [subst_formula subst_term replace_zero];rewrite at_subst,
 parameters_inst,ArithmeticHereditaryNormalSetup.parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next P N n E : subst_formula next_subst (property P N n E)=
 Imp (Le (Succ (Var 0)) (shift_term (base_bound P)))
 (at_depth (rename_parameters S P) (ArithmeticHereditaryNormalSetup.rename_parameters S N)
 (shift_term n) (shift_term E) (Succ (Var 0))).
Proof.
 unfold property;cbn [subst_formula];rewrite at_subst,!next_shift;cbn [subst_term next_subst].
 f_equal;f_equal.
 - unfold subst_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift.
 - unfold ArithmeticHereditaryNormalSetup.subst_parameters,ArithmeticHereditaryNormalSetup.rename_parameters;
   rewrite ArithmeticHereditaryNormalSetup.map_parameters_compose;apply ArithmeticHereditaryNormalSetup.map_parameters_ext;intro t;apply next_shift.
Qed.
Definition use_at G P N n E d H (HA:derives G (at_depth P N n E d))
 (BH:derives G (Le H (append_bound P))) (HR:derives G (represented P d E H)) :
 derives G (environment N (Add n d) H).
Proof.
 pose proof (all_elim G _ H HA) as X;unfold inst in X;cbn [subst_formula] in X;
 rewrite row_subst,parameters_inst,ArithmeticHereditaryNormalSetup.parameters_inst in X;
 cbn [subst_term replace_zero] in X;rewrite !instantiate_shift_term in X.
 exact (imp_elim _ _ _ (imp_elim _ _ _ X BH) HR).
Defined.
Definition export_fact G P N op xs (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (HF:derives G (ArithmeticHereditaryFacts.fact (target_table P) (Succ (target_bound P)) op xs)) :
 derives G (ArithmeticHereditaryFacts.fact (ArithmeticHereditaryNormalSetup.worker_table N)
 (Succ (ArithmeticHereditaryNormalSetup.worker_bound N)) op xs).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [eapply and_left;eapply and_right;exact HC|eapply and_left;exact HC|exact (original_model G P MP)|
 exact (ArithmeticHereditaryNormalSetup.original_model G N MN)|exact (target_model G P MP)|
 exact (ArithmeticHereditaryNormalSetup.worker_model G N MN)|exact HF].
Defined.
Definition lift_normal G P N n k L H F (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SL:derives G (scoped P n k L)) (NL:derives G (environment N n L))
 (BH:derives G (Le H (append_bound P)))
 (EH:derives G (Eq H (ArithmeticLiftedEnvironmentSyntax.lifted F)))
 (HS:derives G (envshift P L F)) : derives G (environment N (Succ n) H).
Proof.
 pose proof (export_fact G P N ArithmeticHereditaryProgram.EnvScope [n;k;L] MP MN HC SL) as SC.
 pose proof (export_fact G P N ArithmeticHereditaryProgram.EnvShift [L;F] MP MN HC HS) as SH.
 assert (HN:derives G (environment N (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted F))).
 { eapply (ArithmeticNormalEnvironmentConstructors.lifted_normal G
   (ArithmeticHereditaryNormalSetup.syntax_bound N) (ArithmeticHereditaryNormalSetup.normal_bound N)
   (ArithmeticHereditaryNormalSetup.worker_bound N) (ArithmeticHereditaryNormalSetup.entry_bound N)
   (Add (ArithmeticHereditaryNormalSetup.worker_bound N) (ArithmeticHereditaryNormalSetup.worker_bound N))
   (ArithmeticHereditaryNormalSetup.syntax_table N) (ArithmeticHereditaryNormalSetup.normal_table N)
   (ArithmeticHereditaryNormalSetup.entry_table N) (ArithmeticHereditaryNormalSetup.worker_table N) n L F);
   [exact (ArithmeticHereditaryNormalSetup.original_model G N MN)|
    exact (ArithmeticHereditaryNormalSetup.normal_model G N MN)|
    exact (ArithmeticHereditaryNormalSetup.entry_model G N MN)|
    exact (ArithmeticHereditaryNormalSetup.worker_model G N MN)|
    exact (ArithmeticHereditaryNormalSetup.capacities G N MN)| | |exact NL|exact SH].
   - eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;L] 0 SC)|apply extend_right].
   - eapply left_equality;[exact EH|eapply transitive;[exact BH|eapply and_right;eapply and_right;exact HC]]. }
 eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[apply symmetry;exact EH|exact tt]].
Defined.
Definition successor_normal G P N d n k E L H (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (RL:derives G (represented P d E L)) (SL:derives G (scoped P (Add n d) (Add k d) L))
 (NL:derives G (environment N (Add n d) L))
 (RH:derives G (represented P (Succ d) E H)) (BH:derives G (Le H (append_bound P))) :
 derives G (environment N (Add n (Succ d)) H).
Proof.
 assert (HN:derives G (environment N (Succ (Add n d)) H)).
 { pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
   pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PN.
   pose proof (renaming _ _ S HC) as PC;rewrite covers_rename in PC.
   pose proof (renaming _ _ S SL) as PS;rewrite scoped_rename in PS;cbn [rename_term] in PS.
   pose proof (renaming _ _ S NL) as PL;rewrite environment_rename in PL;cbn [rename_term] in PL.
   pose proof (renaming _ _ S BH) as PB;cbn [rename_formula] in PB.
   eapply ex_elim;[exact (ArithmeticIteratedEnvironmentSuccessor.adjacent G P d E L H MP RL RH)|].
   unfold shift_formula;rewrite environment_rename;cbn [rename_term].
   eapply lift_normal;[relax PM|relax PN|relax PC|relax PS|relax PL|relax PB|
    eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. }
 eapply transport;[|exact HN];split;[apply symmetry,arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticIteratedNormalSyntax.
Print Assumptions ArithmeticIteratedNormalSyntax.export_fact.
Print Assumptions ArithmeticIteratedNormalSyntax.successor_normal.
