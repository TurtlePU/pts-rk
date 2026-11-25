(** A classified application at product rank at most one has a degree-zero
    argument. Every actual greedy history of its normal beta root is terminal
    after the first round, with no syntactic restriction on the input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedProductGrades ArithmeticFusedCompactVariableOrigin ArithmeticFusedRetainedLambda ArithmeticFusedZeroApplication ArithmeticWorkerBodyAtomicSyntax ArithmeticSourceModelWitnesses ArithmeticWorkerBodyParallelRoot ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticNormalHistorySyntax ArithmeticTypedSourceParallelContractum ArithmeticAtomicRankedHistories.
Module ArithmeticRankOneTerminal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation chain q n t y l L:=(ArithmeticNormalHistorySyntax.history (q 0) (q 5) n t y l L).
Definition atomic G P n D A a av bv g x (M:derives G (conditions P)) (NF:derives G (normal P n x)) (TX:derives G (typing P n D x A)) (TA:derives G (typing P n D A (unary TSort a))) (N:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av])) (B:derives G (ArithmeticTypedProductGrades.bounds av bv g)) (C:derives G (Le g (Succ Zero))):derives G (ArithmeticWorkerBodyAtomicSyntax.seen false P n x).
Proof.
 pose proof (reflects G av Zero (transitive _ _ _ _ (and_left _ _ _ B) C)) as L.
 pose proof (ArithmeticTypedEnvironment.class_intro G P Zero n D A a av N L TA) as Z.
 eapply ArithmeticFusedZeroApplication.normal_nonlambda;[exact M|exact NF|].
 apply imp_intro;eapply (ArithmeticFusedRetainedLambda.contradiction _ P n D x A);[apply under;exact M|apply under,and_intro;assumption|apply under;exact Z|apply here].
Defined.
Theorem history G P q n D ann body x A a av bv g z r L X (M:derives G (conditions P)) (V:derives G (frame q)) (NA:derives G (normal P n ann)) (NB:derives G (normal P (Succ n) body)) (NX:derives G (normal P n x)) (TX:derives G (typing P n D x A)) (TA:derives G (typing P n D A (unary TSort a))) (N:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av])) (B:derives G (ArithmeticTypedProductGrades.bounds av bv g)) (C:derives G (Le g (Succ Zero))) (H:derives G (chain q n (root ann body x) z (Succ r) L))
 (use:forall J f Q,ext G J f->derives J (conditions Q)->derives J (normal Q (rename_term f n) (rename_term f z))->derives J (rename_formula f X)):derives G X.
Proof. eapply (ArithmeticAtomicRankedHistories.history G P q n ann body x z r L);[exact M|exact V|exact NA|exact NB|exact (atomic G P n D A a av bv g x M NX TX TA N B C)|exact NX|exact H|exact use]. Qed.
End ArithmeticRankOneTerminal.
Print Assumptions ArithmeticRankOneTerminal.history.
