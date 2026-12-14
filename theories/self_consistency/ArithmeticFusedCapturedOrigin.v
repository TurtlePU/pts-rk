(** A returned lambda retains a literal ORIGINAL lambda, its original body
    and both source grades. Atomic zero substitution cannot create a new
    lambda head from a nonlambda source. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedSpineImages ArithmeticFusedSpineHead ArithmeticGroundHornSyntax
 ArithmeticTypedProductGrades ArithmeticCheckerFacts.
Module ArithmeticFusedCapturedOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Definition located O k C t B r ann body:=And (ArithmeticTypedEnvironmentSyntax.lambda_point t ann body)
 (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body B r).
Definition proper O k C t B r:=exists_block 2 t (located (up_parameters 2 O) (up 2 k) (up 2 C) (up 2 t)
 (up 2 B) (up 2 r) (Var 1) (Var 0)).
Lemma located_ren O k C t B r ann body f:rename_formula f (located O k C t B r ann body)=located
 (rename_parameters f O) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f B)
 (rename_term f r) (rename_term f ann) (rename_term f body).
Proof. unfold located;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_point_rename,
 ArithmeticWorkerBodyParallelResetGrade.exposed_rename;reflexivity. Qed.
Lemma proper_ren O k C t B r f:rename_formula f (proper O k C t B r)=proper (rename_parameters f O)
 (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f B) (rename_term f r).
Proof. unfold proper;rewrite ArithmeticBoundedClauseSyntax.block_rename,located_ren,up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Local Lemma exposed_sub O k C ann body B r f:subst_formula f (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body B r)=
 ArithmeticWorkerBodyParallelResetGrade.exposed (subst_parameters f O) (subst_term f k) (subst_term f C) (subst_term f ann)
 (subst_term f body) (subst_term f B) (subst_term f r).
Proof. unfold ArithmeticWorkerBodyParallelResetGrade.exposed;rewrite ArithmeticGroundHornSyntax.block_subst,
 ArithmeticWorkerBodyParallelResetGrade.fields_subst,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma located_sub O k C t B r ann body f:subst_formula f (located O k C t B r ann body)=located
 (subst_parameters f O) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f B) (subst_term f r)
 (subst_term f ann) (subst_term f body).
Proof. unfold located;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_point_subst,exposed_sub;reflexivity. Qed.
Lemma proper_sub O k C t B r f:subst_formula f (proper O k C t B r)=proper (subst_parameters f O)
 (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f B) (subst_term f r).
Proof. unfold proper;rewrite ArithmeticGroundHornSyntax.block_subst,located_sub,up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma proper_bounded O k C t B r:bounded (proper O k C t B r).
Proof. unfold proper;apply exists_bounded;unfold located;apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.lambda_point_bounded|].
 unfold ArithmeticWorkerBodyParallelResetGrade.exposed;apply exists_bounded;
 unfold ArithmeticWorkerBodyParallelResetGrade.fields,ArithmeticTypedProductGrades.bounds.
 repeat first [apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|constructor]. Qed.
Definition of_lambda G O k C t B r (MO:derives G (conditions O))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified O r k C B))
 (L:derives G (ArithmeticTypedEnvironmentSyntax.lambda t)):derives G (proper O k C t B r).
Proof.
 pose proof (push 2 t G _ MO) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 t G _ TY) as PT;unfold raise in PT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in PT.
 pose proof (push 2 t G _ NF) as PN;unfold raise in PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN.
 pose proof (push 2 t G _ CL) as PC;unfold raise in PC;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename in PC.
 unfold proper;eapply ArithmeticBoundedBlockMapping.map_block;[|exact L].
 apply and_intro;[apply here|].
 eapply (ArithmeticWorkerBodyParallelResetGrade.graded _ (up_parameters 2 O) (up 2 k) (up 2 C)
 (Var 1) (Var 0) (up 2 B) (up 2 r));[apply under;exact PM| | |apply under;exact PC].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact PN].
   split;[apply eq_reflexivity|split;[apply here|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact PT].
   do 2 (split;[apply eq_reflexivity|]);split;[apply here|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition from_worker G O K k C n E t B r u (MO:derives G (conditions O)) (MK:derives G (conditions K))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified O r k C B))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped K n k E))
 (IM:derives G (ArithmeticFusedSpineImages.images K k E))
 (PR:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E t u))
 (LU:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):derives G (proper O k C t B r).
Proof. exact (of_lambda G O k C t B r MO TY NF CL (ArithmeticFusedSpineHead.headed G K k n E t u MK SC IM PR LU)). Defined.
End ArithmeticFusedCapturedOrigin.
Print Assumptions ArithmeticFusedCapturedOrigin.from_worker.
