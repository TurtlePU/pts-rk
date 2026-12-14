(** Four internally constructible models for any worker bound. All other
    carriers also contain that bound; no finite-model completeness is claimed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryFacts ArithmeticEnvironmentInvariantProgram ArithmeticHereditaryNormalSetup ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax ArithmeticNormalCallBounds ArithmeticWorkerConstructionModelActions.
Module ArithmeticTypedModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition syntax_limit W:=Add W (Add (invoke Natural [Zero;Zero]) (invoke Scope [Succ (Add W W);W])).
Lemma syntax_limit_rename W f : rename_term f (syntax_limit W)=syntax_limit (rename_term f W).
Proof. unfold syntax_limit,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma syntax_limit_subst W f : subst_term f (syntax_limit W)=syntax_limit (subst_term f W).
Proof. unfold syntax_limit,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition normal_limit W:=Add W (ArithmeticNormalCallBounds.both_head (Succ (Add W W)) W).
Lemma normal_limit_rename W f : rename_term f (normal_limit W)=normal_limit (rename_term f W).
Proof. unfold normal_limit,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma normal_limit_subst W f : subst_term f (normal_limit W)=normal_limit (subst_term f W).
Proof. unfold normal_limit,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition entry_limit W:=Add W (invoke Context [Succ (Add W W);W]).
Lemma entry_limit_rename W f : rename_term f (entry_limit W)=entry_limit (rename_term f W).
Proof. unfold entry_limit,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma entry_limit_subst W f : subst_term f (entry_limit W)=entry_limit (subst_term f W).
Proof. unfold entry_limit,ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition model_limit W:=Add (syntax_limit W) (Add (normal_limit W) (Add W (entry_limit W))).
Definition storage W:=capacity (Succ (model_limit W)).
Lemma model_limit_rename W f : rename_term f (model_limit W)=model_limit (rename_term f W).
Proof. unfold model_limit;cbn [rename_term];rewrite syntax_limit_rename,normal_limit_rename,entry_limit_rename;reflexivity. Qed.
Lemma storage_rename W f : rename_term f (storage W)=storage (rename_term f W).
Proof. unfold storage,capacity;cbn [rename_term];rewrite model_limit_rename;reflexivity. Qed.
Lemma model_limit_subst W f : subst_term f (model_limit W)=model_limit (subst_term f W).
Proof. unfold model_limit;cbn [subst_term];rewrite syntax_limit_subst,normal_limit_subst,entry_limit_subst;reflexivity. Qed.
Lemma storage_subst W f : subst_term f (storage W)=storage (subst_term f W).
Proof. unfold storage,capacity;cbn [subst_term];rewrite model_limit_subst;reflexivity. Qed.
Definition instance W R N T A:=HereditaryNormalParameters (syntax_limit W) (normal_limit W) W (entry_limit W) R N T A.
Definition point W R N T A:=And (model (syntax_limit W) R (Succ (syntax_limit W)))
 (And (ArithmeticNormalizedFacts.model (normal_limit W) R (Succ (syntax_limit W)) N (Succ (normal_limit W)))
 (And (ArithmeticHereditaryFacts.model W R (Succ (syntax_limit W)) T (Succ W))
 (ArithmeticEnvironmentInvariantProgram.model Lookup (entry_limit W) N (Succ (normal_limit W)) A (Succ (entry_limit W))))).
Definition package W:=exists_block 4 (storage W) (point (up 4 W) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded W R N T A : bounded (point W R N T A).
Proof. unfold point;apply bounded_and;[apply original_model_bounded|apply bounded_and;
 [apply ArithmeticWorkerConstructionModelActions.normalized_bounded|apply bounded_and;
 [apply hereditary_model_bounded|apply ArithmeticEnvironmentInvariantProgram.model_bounded]]]. Qed.
Lemma package_bounded W : bounded (package W).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma instance_rename W R N T A f : rename_parameters f (instance W R N T A)=instance (rename_term f W) (rename_term f R) (rename_term f N) (rename_term f T) (rename_term f A).
Proof. unfold instance,rename_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table];rewrite syntax_limit_rename,normal_limit_rename,entry_limit_rename;reflexivity. Qed.
Lemma point_rename W R N T A f : rename_formula f (point W R N T A)=point (rename_term f W) (rename_term f R) (rename_term f N) (rename_term f T) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite !model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentInvariantProgram.model_rename;cbn [rename_term];rewrite !syntax_limit_rename,!normal_limit_rename,!entry_limit_rename;reflexivity. Qed.
Lemma package_rename W f : rename_formula f (package W)=package (rename_term f W).
Proof. unfold package;rewrite block_rename,point_rename,storage_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma instance_subst W R N T A f : subst_parameters f (instance W R N T A)=instance (subst_term f W) (subst_term f R) (subst_term f N) (subst_term f T) (subst_term f A).
Proof. unfold instance,subst_parameters,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table];rewrite syntax_limit_subst,normal_limit_subst,entry_limit_subst;reflexivity. Qed.
Lemma point_subst W R N T A f : subst_formula f (point W R N T A)=point (subst_term f W) (subst_term f R) (subst_term f N) (subst_term f T) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite !original_model_subst,ArithmeticWorkerConstructionModelActions.normalized_subst,hereditary_model_subst,ArithmeticEnvironmentInvariantProgram.model_subst;cbn [subst_term];rewrite !syntax_limit_subst,!normal_limit_subst,!entry_limit_subst;reflexivity. Qed.
Lemma package_subst W f : subst_formula f (package W)=package (subst_term f W).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition ready G W R N T A (HM:derives G (point W R N T A)) : derives G (conditions (instance W R N T A)).
Proof.
 unfold conditions,instance;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table].
 apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[eapply and_right;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[|apply eq_reflexivity].
 unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds.
 apply and_intro;[unfold syntax_limit;eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]|].
 apply and_intro;[unfold syntax_limit;eapply transitive;apply ArithmeticDigitBounds.extend_left|].
 apply and_intro;[unfold normal_limit;apply ArithmeticDigitBounds.extend_left|unfold entry_limit;apply ArithmeticDigitBounds.extend_left].
Defined.
Definition syntax_cover G W : derives G (Le W (syntax_limit W)).
Proof. apply extend_right. Defined.
Definition normal_cover G W : derives G (Le W (normal_limit W)).
Proof. apply extend_right. Defined.
Definition entry_cover G W : derives G (Le W (entry_limit W)).
Proof. apply extend_right. Defined.
Ltac sum_cover := first [apply reflexive|apply extend_right|apply ArithmeticDigitBounds.extend_left|
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left];sum_cover].
Definition introduce G W R N T A
 (BR:derives G (Le R (storage W))) (BN:derives G (Le N (storage W)))
 (BT:derives G (Le T (storage W))) (BA:derives G (Le A (storage W)))
 (HM:derives G (point W R N T A)) : derives G (package W).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun z=>match z with 0=>A|1=>T|2=>N|_=>R end)).
 - intros [|[|[|[|z]]]] Hz;try lia;assumption.
 - rewrite point_subst,assign_up;cbn [subst_term];exact HM.
Defined.
End ArithmeticTypedModelSyntax.
Print Assumptions ArithmeticTypedModelSyntax.ready.
Print Assumptions ArithmeticTypedModelSyntax.introduce.
