(** Any simultaneously substituted scoped environment whose code is at
    most w has literal-sort support bounded by w in every image. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax
 ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCallCongruence ArithmeticBinaryConstructors
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors
 ArithmeticWorkerBodySortSetup ArithmeticWorkerBodySortSeed ArithmeticWorkerBodySortSupport ArithmeticShiftNodesSyntax.
Module ArithmeticFusedRankOneSortEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticWorkerBodySortSetup.ArithmeticWorkerBodySortSetup.
Definition source Q S n E:=ArithmeticEnvironmentInvariantProgram.fact S (Succ (worker_bound Q)) n E.
Definition models Q S:=And (conditions Q) (And (ArithmeticEnvironmentInvariantProgram.model Scope (worker_bound Q) (syntax_table Q) (Succ (syntax_bound Q)) S (Succ (worker_bound Q)))
 (Le (ArithmeticWorkerBodySortSupport.query (literal_bound Q) (literal_bound Q)) (support_bound Q))).
Definition item Q S n E:=Imp (source Q S n E) (Imp (Le E (literal_bound Q)) (listed Q E)).
Definition property Q S n:=item (rename_parameters Datatypes.S Q) (shift_term S) (shift_term n) (Var 0).
Lemma source_ren Q S n E f:rename_formula f (source Q S n E)=source (rename_parameters f Q) (rename_term f S) (rename_term f n) (rename_term f E).
Proof. unfold source;rewrite ArithmeticEnvironmentInvariantProgram.fact_rename;reflexivity. Qed.
Lemma models_ren Q S f:rename_formula f (models Q S)=models (rename_parameters f Q) (rename_term f S).
Proof. unfold models;cbn [rename_formula];rewrite conditions_rename,ArithmeticEnvironmentInvariantProgram.model_rename;unfold ArithmeticWorkerBodySortSupport.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma item_bounded Q S n E:bounded (item Q S n E).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma item_ren Q S n E f:rename_formula f (item Q S n E)=item (rename_parameters f Q) (rename_term f S) (rename_term f n) (rename_term f E).
Proof. unfold item;cbn [rename_formula];rewrite source_ren,listed_rename;reflexivity. Qed.
Lemma item_sub Q S n E f:subst_formula f (item Q S n E)=item (subst_parameters f Q) (subst_term f S) (subst_term f n) (subst_term f E).
Proof. unfold item,source,ArithmeticEnvironmentInvariantProgram.fact;cbn [subst_formula];rewrite fact_subst,listed_subst;reflexivity. Qed.
Lemma opened Q S n E:inst E (property Q S n)=item Q S n E.
Proof. unfold inst,property;rewrite item_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren Q S n f:rename_formula (lift_rename f) (property Q S n)=property (rename_parameters f Q) (rename_term f S) (rename_term f n).
Proof. unfold property;rewrite item_ren,parameters_shift,!rename_shift;reflexivity. Qed.
Definition head_bound G Q S n E (M:derives G (models Q S)) (H:derives G (source Q S n E)):
 derives G (Le (ArithmeticEnvironmentInvariantProgram.query (literal_bound Q) E) (list_bound Q)).
Proof. apply (list_head _ Q E (and_left _ _ _ M)),ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;E] 1 H). Defined.
Definition step G Q S n E (M:derives G (models Q S)) (I:derives G (before (property Q S n) E))
 (H:derives G (source Q S n E)) (B:derives G (Le E (literal_bound Q))):derives G (listed Q E).
Proof.
 pose proof (head_bound _ _ _ _ _ M H) as L.
 eapply (ArithmeticEnvironmentInvariantProgram.cases G Scope (worker_bound Q) (syntax_table Q) (Succ (syntax_bound Q)) S (Succ (worker_bound Q)) n E);
 [|eapply and_left;eapply and_right;exact M|exact H]. split;[|split;[|exact tt]].
 - pose proof (push 1 (worker_bound Q) G _ M) as PM;unfold raise in PM;rewrite models_ren in PM.
   pose proof (push 1 (worker_bound Q) G _ L) as PL;unfold raise in PL;cbn [rename_formula] in PL;rewrite ArithmeticEnvironmentInvariantProgram.query_rename in PL.
   unfold branch,raise;rewrite listed_rename.
   match goal with |-derives ?J _=>pose proof (argument J ArithmeticEnvironmentInvariantProgram.empty_rule (syntax_table Q) (Succ (syntax_bound Q)) S (Succ (worker_bound Q)) Context [Var 0;atom GEmpty] [n;E] 1 eq_refl (here _ _)) as EQ end.
   cbn [nth] in EQ;eapply listed_equal;[exact EQ|].
   eapply ArithmeticEnvironmentInvariantConstructors.empty;[apply list_model;apply under;eapply and_left;exact PM|].
   eapply left_equality;[apply ArithmeticShiftNodesSyntax.query_equal;[apply eq_reflexivity|apply symmetry;exact EQ]|apply under;exact PL].
 - pose proof (push 3 (worker_bound Q) G _ M) as PM;unfold raise in PM;rewrite models_ren in PM.
   pose proof (push 3 (worker_bound Q) G _ I) as PI;unfold raise in PI;rewrite before_rename,prop_ren in PI.
   pose proof (push 3 (worker_bound Q) G _ L) as PL;unfold raise in PL;cbn [rename_formula] in PL;rewrite ArithmeticEnvironmentInvariantProgram.query_rename in PL.
   pose proof (push 3 (worker_bound Q) G _ B) as PB;unfold raise in PB;cbn [rename_formula] in PB.
   unfold branch,raise;rewrite listed_rename.
   pose (r:=ArithmeticEnvironmentInvariantProgram.extension_rule Scope).
   match goal with |-derives ?J _=>
   pose proof (argument J r (syntax_table Q) (Succ (syntax_bound Q)) S (Succ (worker_bound Q)) Context [Var 0;binary GExtend (Var 1) (Var 2)] [n;E] 0 eq_refl (here _ _)) as EN;
   pose proof (argument J r (syntax_table Q) (Succ (syntax_bound Q)) S (Succ (worker_bound Q)) Context [Var 0;binary GExtend (Var 1) (Var 2)] [n;E] 1 eq_refl (here _ _)) as EQ;
   pose proof (recursive_premise J r (syntax_table Q) (Succ (syntax_bound Q)) S (Succ (worker_bound Q)) (ArithmeticEnvironmentInvariantProgram.query n E)
    0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as Tail;
   pose proof (external_premise J r (syntax_table Q) (Succ (syntax_bound Q)) S (Succ (worker_bound Q)) (ArithmeticEnvironmentInvariantProgram.query n E)
    0 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as Term end.
   cbn [nth] in EN,EQ.
   match goal with |-derives ?J _=>assert (ltE:derives J (Le (Succ (Var 1)) (up 3 E))) by (eapply right_equality;[exact EQ|apply ArithmeticBinaryConstructors.first_bound]);
    assert (bt:derives J (Le (Var 2) (literal_bound (up_parameters 3 Q)))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|
     eapply left_equality;[apply symmetry;exact EQ|apply under;exact PB]]) end.
   eapply listed_equal;[exact EQ|].
   eapply ArithmeticEnvironmentInvariantConstructors.extension;[apply list_model;apply under;eapply and_left;exact PM| | |].
   + pose proof (ArithmeticPrefixRules.use_row _ _ _ _ (under _ _ _ PI) ltE) as IH;rewrite opened in IH.
     eapply imp_elim;[eapply imp_elim;[exact IH|eapply ArithmeticFactTransport.transport;[|exact Tail];split;[exact EN|split;[apply eq_reflexivity|exact tt]]]|].
     eapply transitive;[eapply ArithmeticCallBounds.forget_successor;exact ltE|apply under;exact PB].
   + eapply (ArithmeticWorkerBodySortSeed.seed _ _ _ _ _ _ _ (Var 0));
     [apply syntax_model;apply under;eapply and_left;exact PM|apply support_model;apply under;eapply and_left;exact PM|
      apply under;do 2 eapply and_right;exact PM|exact bt|exact Term].
   + eapply left_equality;[apply ArithmeticShiftNodesSyntax.query_equal;[apply eq_reflexivity|apply symmetry;exact EQ]|apply under;exact PL].
Defined.
Definition initial G Q S n E (M:derives G (models Q S)) (H:derives G (source Q S n E)) (B:derives G (Le E (literal_bound Q))):derives G (listed Q E).
Proof. assert (ALL:derives G (All (property Q S n))).
 { apply ArithmeticStrongInduction.course_of_values;[apply item_bounded|].
   pose proof (renaming _ _ Datatypes.S M) as PM;rewrite models_ren in PM.
   apply all_intro,imp_intro,imp_intro,imp_intro;eapply step;[relax PM| |apply under,here|apply here].
   apply under,under;match goal with |-derives (?X::_) ?Y=>replace X with Y;[apply here|] end;unfold past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. }
 pose proof (all_elim G _ E ALL) as I;rewrite opened in I;eapply imp_elim;[eapply imp_elim;[exact I|exact H]|exact B].
Defined.
End ArithmeticFusedRankOneSortEntries.
Print Assumptions ArithmeticFusedRankOneSortEntries.initial.
