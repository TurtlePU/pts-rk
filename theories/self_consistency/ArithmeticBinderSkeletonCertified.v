(** The finite grammar is constructed in EA and eliminated at the earlier worker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornClosureLaws
 ArithmeticPositiveActions ArithmeticHornPruning ArithmeticHornCases ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticGroundClauseConstruction
 ArithmeticClauseArguments ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticCallBounds ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticBinderSkeletonSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticBinderSkeletonGrammar ArithmeticOffsetContextData ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticDigitSubstitution ArithmeticPositiveBinderDomain ArithmeticPositiveBinderReplay ArithmeticPositiveBinderSplit ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticBinderSkeletonLower.
Module ArithmeticBinderSkeletonCertified.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
 ArithmeticHornCases.ArithmeticHornCases ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticBinderSkeletonGrammar.ArithmeticBinderSkeletonGrammar ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition pure W t:=BAll (capacity (Succ (width W))) (Imp (model (shift_term W) (Var 0)) (member (Var 0) (shift_term t))).
Lemma model_subst W X f:subst_formula f (model W X)=model (subst_term f W) (subst_term f X).
Proof. unfold model,width;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.original_operator_subst,!ArithmeticOffsetContextData.binary_subst;reflexivity. Qed.
Lemma pure_rename W t f:rename_formula f (pure W t)=pure (rename_term f W) (rename_term f t).
Proof. unfold pure,BAll,width,capacity;cbn [rename_formula rename_term];rewrite model_rename,member_rename,!rename_shift;reflexivity. Qed.
Definition at_table G W t X (P:derives G (pure W t)) (B:derives G (Le X (capacity (Succ (width W))))) (M:derives G (model W X)):derives G (member X t).
Proof. pose proof (all_elim _ _ X P) as Q;unfold pure,inst,BAll in Q;cbn [subst_formula] in Q;rewrite model_subst,member_subst,!instantiate_shift_term in Q;exact (imp_elim _ _ _ (imp_elim _ _ _ Q B) M). Defined.
Definition leaf G W var a (H:derives G (Le (unary (leaf_tag var) a) (width W))):derives G (pure W (unary (leaf_tag var) a)).
Proof. pose proof (renaming _ _ Datatypes.S H) as H1;apply all_intro,imp_intro,imp_intro;destruct var;[apply (leaf_member _ (shift_term W) _ true (shift_term a))|apply (leaf_member _ (shift_term W) _ false (shift_term a))];first [apply here|do 2 apply under;cbn [rename_formula] in H1;unfold width in H1;rewrite !binary_rename in H1;exact H1]. Defined.
Definition binder G W lam a b (H:derives G (Le (binary (binder_tag lam) a b) (width W))) (A:derives G (pure W a)) (B:derives G (pure W b)):
 derives G (pure W (binary (binder_tag lam) a b)).
Proof. pose proof (renaming _ _ Datatypes.S H) as H1;pose proof (renaming _ _ Datatypes.S A) as A1;rewrite pure_rename in A1;pose proof (renaming _ _ Datatypes.S B) as B1;rewrite pure_rename in B1.
 apply all_intro,imp_intro,imp_intro;replace (shift_term (binary (binder_tag lam) a b)) with (binary (binder_tag lam) (shift_term a) (shift_term b)) by (symmetry;apply binary_rename);apply (binder_member _ (shift_term W) _ lam);[apply here|eapply at_table;[do 2 apply under;exact A1|apply under,here|apply here]|eapply at_table;[do 2 apply under;exact B1|apply under,here|apply here]|do 2 apply under;cbn [rename_formula] in H1;unfold width in H1;rewrite !binary_rename in H1;exact H1].
Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Theorem earlier G S N p (H:derives G (ArithmeticPositiveBinderReplay.request S N p)) (E:derives G (ArithmeticHereditaryNormalSyntax.environment S (p 1) (p 3)))
 (K:derives G (pure (worker_bound S) (p 4))):derives G (ArithmeticTypedEnvironmentSyntax.replaced N (p 6) (p 1) (p 3) (p 4) (p 5)).
Proof.
 eapply ex_elim;[exact (models G (worker_bound S))|].
 pose proof (renaming _ _ Datatypes.S H) as H1;rewrite ArithmeticPositiveBinderReplay.request_rename in H1;
 pose proof (renaming _ _ Datatypes.S E) as E1;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in E1;
 pose proof (renaming _ _ Datatypes.S K) as K1;rewrite pure_rename in K1.
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename.
 eapply and_right;eapply (ArithmeticPositiveBinderSplit.from_rank_zero _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N)
 (ArithmeticSourcePremiseInduction.acted Datatypes.S p) (shift_term (p 5)));[apply under;exact H1|apply under;exact E1|].
 eapply ArithmeticBinderSkeletonLower.lower;[apply under;get H1|eapply closed;eapply and_right;apply here|eapply at_table;[apply under;exact K1|eapply and_left;apply here|eapply and_right;apply here]|apply under;get H1].
Qed.
End ArithmeticBinderSkeletonCertified.
Print Assumptions ArithmeticBinderSkeletonCertified.leaf.
Print Assumptions ArithmeticBinderSkeletonCertified.binder.
Print Assumptions ArithmeticBinderSkeletonCertified.earlier.
