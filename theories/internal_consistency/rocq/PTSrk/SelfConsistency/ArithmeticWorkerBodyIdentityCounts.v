(** The actual identity in a reset contains only one-node variables. Its
    arbitrary binder shifts preserve that entry bound, independently of the
    code of the environment or its observing table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDigitSubstitution ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticIdentityEnvironmentViews ArithmeticEnvironmentNodesSetup ArithmeticEnvironmentNodes ArithmeticEnvironmentNodesPreservation
 ArithmeticAdditionOrder ArithmeticFactTransport ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax ArithmeticSharedEnvironmentAgreement ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticPushEnvironmentViews ArithmeticBoundedTermNodes
 ArithmeticReplacementNodes ArithmeticReplacementNodesSyntax ArithmeticWorkerBodyZeroSyntax ArithmeticWorkerBodyZeroProjection ArithmeticTermNodesProgram.
Module ArithmeticWorkerBodyIdentityCounts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.

Definition worker P H:=ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (raw_bound P)).
Definition identity P H n E:=ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) Identity [n;E].
Definition point P H n E:=Imp (identity P H n E) (listed P E).
Definition row P H n:=BAll (raw_bound P) (point (rename_parameters Datatypes.S P) (shift_term H) (shift_term n) (Var 0)).
Definition property P H:=row (rename_parameters Datatypes.S P) (shift_term H) (Var 0).
Lemma worker_rename P H f : rename_formula f (worker P H)=worker (rename_parameters f P) (rename_term f H).
Proof. unfold worker;rewrite ArithmeticHereditaryFacts.model_rename;reflexivity. Qed.
Lemma point_rename P H n E f : rename_formula f (point P H n E)=point (rename_parameters f P) (rename_term f H) (rename_term f n) (rename_term f E).
Proof. unfold point,identity;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,listed_rename;reflexivity. Qed.
Lemma point_subst P H n E f : subst_formula f (point P H n E)=point (subst_parameters f P) (subst_term f H) (subst_term f n) (subst_term f E).
Proof. unfold point,identity,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite fact_subst,listed_subst;reflexivity. Qed.
Lemma params_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. destruct P;unfold subst_parameters,rename_parameters,map_parameters;cbn;rewrite !lift_shift;reflexivity. Qed.
Lemma row_rename P H n f : rename_formula f (row P H n)=row (rename_parameters f P) (rename_term f H) (rename_term f n).
Proof. unfold row,BAll;cbn [rename_formula rename_term];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma row_subst P H n f : subst_formula f (row P H n)=row (subst_parameters f P) (subst_term f H) (subst_term f n).
Proof. unfold row,BAll;cbn [subst_formula subst_term];rewrite point_subst,params_lift,!lift_shift;reflexivity. Qed.
Lemma property_inst P H n : inst n (property P H)=row P H n.
Proof. unfold property,inst;rewrite row_subst,parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma params_next P : subst_parameters next_subst (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S P.
Proof. destruct P;unfold subst_parameters,rename_parameters,map_parameters;cbn;rewrite !next_shift;reflexivity. Qed.
Definition use G P H n E (IR:derives G (row P H n)) (I:derives G (identity P H n E)) : derives G (listed P E).
Proof. pose proof (all_elim G _ E IR) as F;unfold inst in F;cbn [subst_formula subst_term replace_zero] in F;rewrite point_subst,parameters_inst,!instantiate_shift_term in F.
 eapply imp_elim;[eapply imp_elim;[exact F|exact (ArithmeticHereditaryConstructors.recursive_field G _ H Identity [n;E] 1 I)]|exact I]. Defined.
Definition empty G P H E (M:derives G (conditions P)) (MW:derives G (worker P H)) (I:derives G (identity P H Zero E)) : derives G (listed P E).
Proof.
 pose proof (ArithmeticIdentityEnvironmentViews.empty_value G _ _ _ _ E MW I) as EQ.
 eapply listed_equal;[apply symmetry;exact EQ|]. eapply ArithmeticEnvironmentNodes.empty;[exact (list_model G P M)|apply list_head;[exact M|]].
 eapply left_equality;[exact EQ|exact (ArithmeticHereditaryConstructors.recursive_field G _ H Identity [Zero;E] 1 I)].
Defined.
Definition next G P H n E (M:derives G (conditions P)) (MW:derives G (worker P H))
 (IR:derives G (row P H n)) (I:derives G (identity P H (Succ n) E)) : derives G (listed P E).
Proof.
 pose proof (push 2 (raw_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (raw_bound P) G _ MW) as PW;unfold raise in PW;rewrite worker_rename in PW.
 pose proof (push 2 (raw_bound P) G _ IR) as PR;unfold raise in PR;rewrite row_rename in PR.
 pose proof (push 2 (raw_bound P) G _ (ArithmeticHereditaryConstructors.recursive_field G _ H Identity [Succ n;E] 1 I)) as PE;
 unfold raise in PE;cbn [nth rename_formula] in PE.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (raw_bound P));[|exact (ArithmeticIdentityEnvironmentViews.successor_view G _ _ _ _ n E MW I)].
 unfold raise;rewrite listed_rename.
 match goal with |-derives (?F::?Ctx) _=>pose proof (and_left _ _ _ (here Ctx F)) as EQ end.
 eapply listed_equal;[apply symmetry;exact EQ|]. eapply (ArithmeticEnvironmentNodesPreservation.lift _ (up_parameters 2 P) (Var 1) (Var 0));
 [relax PM|eapply use;[relax PR|eapply and_left;eapply and_right;apply here]| |eapply left_equality;[exact EQ|relax PE]].
 eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ true false);[relax PW|apply raw_model;relax PM|do 2 eapply and_right;apply here].
Defined.
Definition all G P H (M:derives G (conditions P)) (MW:derives G (worker P H)) : derives G (All (property P H)).
Proof.
 apply induct;[apply bounded_all,bounded_imp;apply ArithmeticCheckerFacts.fact_bounded| |].
 - rewrite property_inst. pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM.
   pose proof (renaming _ _ Datatypes.S MW) as PW;rewrite worker_rename in PW.
   apply all_intro,imp_intro,imp_intro;eapply empty;[relax PM|relax PW|apply here].
 - pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM.
   pose proof (renaming _ _ Datatypes.S MW) as PW;rewrite worker_rename in PW.
   apply all_intro,imp_intro;unfold property;rewrite row_subst,params_next,next_shift;cbn [subst_term next_subst].
   match goal with |-derives (?F::?C) _=>pose proof (renaming _ _ Datatypes.S (here C F)) as PR;rewrite row_rename in PR end.
   match goal with |-derives (?F::_) _=>pose proof (renaming _ _ Datatypes.S (under _ F _ PM)) as PM2 end;rewrite conditions_rename in PM2.
   match goal with |-derives (?F::_) _=>pose proof (renaming _ _ Datatypes.S (under _ F _ PW)) as PW2 end;rewrite worker_rename in PW2.
   apply all_intro,imp_intro,imp_intro;eapply next;[relax PM2|relax PW2|relax PR|apply here].
Defined.
Definition bounded_identity G P H n E (M:derives G (conditions P)) (MW:derives G (worker P H)) (I:derives G (identity P H n E)) : derives G (listed P E).
Proof. pose proof (all_elim _ _ n (all _ _ _ M MW)) as F;rewrite property_inst in F;exact (use _ _ _ _ _ F I). Defined.

Definition bounded_push G P H n u E (M:derives G (conditions P)) (MW:derives G (worker P H))
 (image:derives G (entry P u)) (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) Push [Zero;n;u;E])) : derives G (listed P E).
Proof.
 pose proof (push 1 (raw_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (raw_bound P) G _ MW) as PW;unfold raise in PW;rewrite worker_rename in PW.
 pose proof (push 1 (raw_bound P) G _ image) as PU;unfold raise in PU;rewrite entry_rename in PU.
 pose proof (push 1 (raw_bound P) G _ (ArithmeticHereditaryConstructors.recursive_field G _ H Push [Zero;n;u;E] 3 F)) as PE;
 unfold raise in PE;cbn [nth rename_formula] in PE.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 (raw_bound P));[|exact (ArithmeticPushEnvironmentViews.base_view _ _ _ _ H n u E MW F)].
 unfold raise;rewrite listed_rename.
 match goal with |-derives (?A::?C) _=>pose proof (and_left _ _ _ (here C A)) as EQ end.
 eapply listed_equal;[apply symmetry;exact EQ|].
 eapply ArithmeticEnvironmentNodes.extend_entry;[apply list_model;relax PM|eapply bounded_identity;[relax PM|relax PW|eapply and_right;apply here]|
 relax PU|apply list_head;[relax PM|eapply left_equality;[exact EQ|relax PE]]].
Defined.
Definition substituted G P H n E t u v d (M:derives G (conditions P)) (MW:derives G (worker P H))
 (budget:derives G (ArithmeticReplacementNodesSyntax.capacity P (Mul d (entry_bound P))))
 (body:derives G (ArithmeticTermNodesProgram.fact (node_bound P) (node_table P) t d)) (image:derives G (entry P u))
 (HP:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) Push [Zero;n;u;E]))
 (F:derives G (ArithmeticWorkerBodyZeroSyntax.hered (raw_bound P) H n E t v)) :
 derives G (ArithmeticReplacementNodesSyntax.result P d v).
Proof. eapply ArithmeticReplacementNodes.bound;[exact M|exact budget|exact (bounded_push _ _ _ _ _ _ M MW image HP)|exact body|].
 eapply ArithmeticWorkerBodyZeroProjection.project;[exact MW|exact (raw_model _ _ M)|exact F].
Defined.

Definition single_count G P H n t u v d (M:derives G (conditions P)) (MW:derives G (worker P H))
 (budget:derives G (ArithmeticReplacementNodesSyntax.capacity P (Mul d (entry_bound P))))
 (body:derives G (ArithmeticTermNodesProgram.fact (node_bound P) (node_table P) t d)) (image:derives G (entry P u))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) SubstituteForm [Zero;Zero;n;t;u;v])) :
 derives G (ArithmeticReplacementNodesSyntax.result P d v).
Proof.
 eapply (ArithmeticHereditaryFacts.cases _ SubstituteForm (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (raw_bound P))
 [Zero;Zero;n;t;u;v]);[|exact MW|exact F]. split;[|exact tt].
 pose proof (push 7 (raw_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (raw_bound P) G _ MW) as PW;unfold raise in PW;rewrite worker_rename in PW.
 pose proof (push 7 (raw_bound P) G _ budget) as PB;unfold raise in PB;rewrite ArithmeticReplacementNodesSyntax.capacity_rename in PB.
 pose proof (push 7 (raw_bound P) G _ body) as PT;unfold raise in PT;rewrite ArithmeticTermNodesProgram.fact_rename in PT.
 pose proof (push 7 (raw_bound P) G _ image) as PU;unfold raise in PU;rewrite entry_rename in PU.
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticReplacementNodesSyntax.result_rename.
 let args:=constr:([Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]) in
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 0 ER;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 1 EZ;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 2 EN;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 3 ET;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 4 EU;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 5 EV.
 ArithmeticWorkerBodyZeroProjection.recursive_at substitute_form 0 Push [Var 1;Var 2;Var 4;Var 6] hp.
 ArithmeticWorkerBodyZeroProjection.recursive_at substitute_form 1 Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] hr.
 eapply (substituted _ (up_parameters 7 P) (up 7 H) (up 7 n) (Var 6) (up 7 t) (up 7 u));[relax PM|relax PW|relax PB|relax PT|relax PU| |].
 - eapply ArithmeticFactTransport.transport;[|exact hp]. split;[exact EZ|split;[exact EN|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact hr]. split;[exact ER|split;[|split;[apply eq_reflexivity|split;[exact ET|split;[exact EV|exact tt]]]]].
   eapply transitivity;[apply addition;[exact EZ|exact EN]|apply ArithmeticAdditionOrder.left_zero].
Defined.
End ArithmeticWorkerBodyIdentityCounts.
Print Assumptions ArithmeticWorkerBodyIdentityCounts.bounded_identity.
Print Assumptions ArithmeticWorkerBodyIdentityCounts.single_count.
