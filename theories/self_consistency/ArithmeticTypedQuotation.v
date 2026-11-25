(** Quotation enlarges only the normal and entry tables. Syntax and worker
    carriers stay fixed, so quotation introduces no circular capacity demand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticDomainDeductions ArithmeticFiniteSetActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence
 ArithmeticEnvironmentInvariantProgram ArithmeticWorkerConstructionModelActions ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax
 ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax ArithmeticNormalQuotation ArithmeticIteratedEnvironmentBounds.
Module ArithmeticTypedQuotation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition limit Q:=Add (normal_bound Q) (ArithmeticQuoteEnvelopes.limit (normal_bound Q)).
Definition storage Q:=capacity (Succ (Add (limit Q) (entry_bound Q))).
Definition instance Q N J:=HereditaryNormalParameters (syntax_bound Q) (limit Q)
 (worker_bound Q) (entry_bound Q) (syntax_table Q) N (worker_table Q) J.
Definition point Q N J:=And
 (ArithmeticNormalizedFacts.model (limit Q) (syntax_table Q) (Succ (syntax_bound Q)) N (Succ (limit Q)))
 (ArithmeticEnvironmentInvariantProgram.model Lookup (entry_bound Q) N (Succ (limit Q)) J (Succ (entry_bound Q))).
Definition package Q:=exists_block 2 (storage Q) (point (up_parameters 2 Q) (Var 1) (Var 0)).
Lemma limit_rename Q f : rename_term f (limit Q)=limit (rename_parameters f Q).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticQuoteEnvelopes.limit_rename;reflexivity. Qed.
Lemma limit_subst Q f : subst_term f (limit Q)=limit (subst_parameters f Q).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticQuoteEnvelopes.limit_subst;reflexivity. Qed.
Lemma storage_rename Q f : rename_term f (storage Q)=storage (rename_parameters f Q).
Proof. unfold storage,capacity;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma instance_rename Q N J f : rename_parameters f (instance Q N J)=
 instance (rename_parameters f Q) (rename_term f N) (rename_term f J).
Proof. unfold instance,rename_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table];rewrite limit_rename;reflexivity. Qed.
Lemma point_rename Q N J f : rename_formula f (point Q N J)=
 point (rename_parameters f Q) (rename_term f N) (rename_term f J).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.model_rename,ArithmeticEnvironmentInvariantProgram.model_rename;
 cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma point_subst Q N J f : subst_formula f (point Q N J)=
 point (subst_parameters f Q) (subst_term f N) (subst_term f J).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticWorkerConstructionModelActions.normalized_subst,ArithmeticEnvironmentInvariantProgram.model_subst;
 cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Lemma package_rename Q f : rename_formula f (package Q)=package (rename_parameters f Q).
Proof. unfold package;rewrite block_rename,point_rename,storage_rename,up_parameters_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_bounded Q N J : bounded (point Q N J).
Proof. apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|apply ArithmeticEnvironmentInvariantProgram.model_bounded]. Qed.
Lemma package_bounded Q : bounded (package Q).
Proof. apply exists_bounded,point_bounded. Qed.
Definition normal_cover G Q : derives G (Le (normal_bound Q) (limit Q)).
Proof. apply extend_right. Defined.
Definition quote_cover G Q : derives G (Le (ArithmeticQuoteEnvelopes.limit (normal_bound Q)) (limit Q)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition ready G Q N J (MQ:derives G (conditions Q)) (HM:derives G (point Q N J)) :
 derives G (conditions (instance Q N J)).
Proof.
 unfold conditions,instance;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table].
 apply and_intro;[exact (original_model G Q MQ)|].
 apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[exact (worker_model G Q MQ)|].
 apply and_intro;[eapply and_right;exact HM|].
 apply and_intro;[|apply eq_reflexivity].
 pose proof (capacities G Q MQ) as HC.
 unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds in *.
 apply and_intro;[eapply and_left;exact HC|].
 apply and_intro;[eapply and_left;eapply and_right;exact HC|].
 apply and_intro;[eapply transitive;[eapply and_left;eapply and_right;eapply and_right;exact HC|apply normal_cover]|
 eapply and_right;eapply and_right;eapply and_right;exact HC].
Defined.
Definition quote G Q N J n t (MQ:derives G (conditions Q)) (HM:derives G (point Q N J))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal Q n t)) :
 derives G (ArithmeticQuoteOutputSyntax.certificate true (limit Q) N n t).
Proof. eapply ArithmeticNormalQuotation.quote_normal;
 [exact (normal_model G Q MQ)|eapply and_left;exact HM|apply quote_cover|exact HN]. Defined.
Definition after_2 G Q N J
 (MN:derives G (ArithmeticNormalizedFacts.model (limit Q) (syntax_table Q) (Succ (syntax_bound Q)) N (Succ (limit Q))))
 (BN:derives G (Le N (capacity (Succ (limit Q)))))
 (MJ:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup (entry_bound Q) N (Succ (limit Q)) J (Succ (entry_bound Q))))
 (BJ:derives G (Le J (capacity (Succ (entry_bound Q))))) : derives G (package Q).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>J|_=>N end)).
 - intros [|[|z]] Hz;try lia;unfold storage;eapply transitive;
   [exact BJ|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;apply ArithmeticDigitBounds.extend_left|
    exact BN|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;apply extend_right].
 - rewrite point_subst,parameters_assign;cbn [subst_term];apply and_intro;assumption.
Defined.
Definition after_1 G Q N
 (MN:derives G (ArithmeticNormalizedFacts.model (limit Q) (syntax_table Q) (Succ (syntax_bound Q)) N (Succ (limit Q))))
 (BN:derives G (Le N (capacity (Succ (limit Q))))) : derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S MN) as PM;rewrite ArithmeticNormalizedFacts.model_rename in PM;cbn [rename_term] in PM;rewrite limit_rename in PM.
 pose proof (renaming _ _ Datatypes.S BN) as PB;change (derives (map (rename_formula Datatypes.S) G) (Le (shift_term N) (capacity (Succ (rename_term Datatypes.S (limit Q)))))) in PB;rewrite limit_rename in PB.
 pose proof (ArithmeticEnvironmentInvariantProgram.exists_model G Lookup (entry_bound Q) N (Succ (limit Q)) (Succ (entry_bound Q))) as HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_2 _ (rename_parameters Datatypes.S Q) (shift_term N) (Var 0));
 [relax PM|relax PB| |].
 - rewrite <-limit_rename.
   eapply and_right;apply here.
 - eapply and_left;apply here.
Defined.
Definition construct G Q : derives G (package Q).
Proof.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (limit Q) (syntax_table Q) (Succ (syntax_bound Q)) (Succ (limit Q))) as HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_1 _ (rename_parameters Datatypes.S Q) (Var 0)).
 - rewrite <-limit_rename;eapply and_right;apply here.
 - unfold capacity;rewrite <-limit_rename;eapply and_left;apply here.
Defined.
End ArithmeticTypedQuotation.
Print Assumptions ArithmeticTypedQuotation.ready.
Print Assumptions ArithmeticTypedQuotation.quote.
Print Assumptions ArithmeticTypedQuotation.construct.
