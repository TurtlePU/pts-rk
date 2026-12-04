(** A generated normal declaration admits self-readback in the same terminal
    table as the hereditary results. The temporary normal model depends
    only on an allowance for the scope and the declaration code. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticPolynomialWorkerScope ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecovery
 ArithmeticQuoteOutputSyntax ArithmeticQuoteEnvelopes ArithmeticNormalQuotation.
Module ArithmeticFusedDomainQuotation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition small D:=ArithmeticRawNormalRecoverySyntax.limit (invoke Scope [D;D]).
Definition capacity D:=ArithmeticQuoteEnvelopes.limit (small D).
Lemma small_rename D f : rename_term f (small D)=small (rename_term f D).
Proof. unfold small;rewrite ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma capacity_rename D f : rename_term f (capacity D)=capacity (rename_term f D).
Proof. unfold capacity;rewrite ArithmeticQuoteEnvelopes.limit_rename,small_rename;reflexivity. Qed.
Definition from_model G N D M n t (MN:derives G (conditions N))
 (MM:derives G (ArithmeticNormalizedFacts.model (small D) (syntax_table N) (Succ (syntax_bound N)) M (Succ (small D))))
 (BS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity D) (syntax_bound N)))
 (BR:derives G (Le (capacity D) (normal_bound N)))
 (BN:derives G (Le n D)) (BT:derives G (Le t D)) (HN:derives G (ArithmeticHereditaryNormalSyntax.normal N n t)) :
 derives G (ArithmeticQuoteOutputSyntax.certificate true (normal_bound N) (normal_table N) n t).
Proof.
 pose proof (original_model G N MN) as MO.
 pose proof (normal_model G N MN) as MT.
 eapply ArithmeticNormalQuotation.quote_normal;[exact MM|exact MT|exact BR|].
 eapply (ArithmeticRawNormalRecovery.recover _ true);[exact MT|exact MO|exact MM|apply reflexive|exact HN| |].
 - exact (ArithmeticPolynomialWorkerScope.from_normal G N D _ _ n t MN MO BS BN BT HN).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact BN|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact BT|apply reflexive].
Defined.
Definition quote G N D n t (MN:derives G (conditions N))
 (BS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity D) (syntax_bound N)))
 (BR:derives G (Le (capacity D) (normal_bound N)))
 (BN:derives G (Le n D)) (BT:derives G (Le t D)) (HN:derives G (ArithmeticHereditaryNormalSyntax.normal N n t)) :
 derives G (ArithmeticQuoteOutputSyntax.certificate true (normal_bound N) (normal_table N) n t).
Proof.
 pose proof (renaming _ _ S MN) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S BS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticPolynomialWorkerScope.capacity_rename in PS.
 pose proof (renaming _ _ S BR) as PR;cbn [rename_formula] in PR;rewrite capacity_rename in PR.
 pose proof (renaming _ _ S BN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ S BT) as PT;cbn [rename_formula] in PT.
 pose proof (renaming _ _ S HN) as PH;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PH.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (small D) (syntax_table N)
    (Succ (syntax_bound N)) (Succ (small D)))|].
 unfold shift_formula;rewrite ArithmeticQuoteOutputSyntax.certificate_rename.
 eapply (from_model _ (rename_parameters S N) (shift_term D) (Var 0));
 [relax PM|unfold shift_term;rewrite <-small_rename;eapply and_right;apply here|relax PS|relax PR|relax PN|relax PT|relax PH].
Defined.
End ArithmeticFusedDomainQuotation.
Print Assumptions ArithmeticFusedDomainQuotation.quote.
