(** Read the edge and its exact endpoints from an original one-round history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax
 ArithmeticGradedSourceRemainder ArithmeticGuardedSweepRemainder.
Module ArithmeticGuardedUnitHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Definition named G p n x y len (e:derives G (Eq len (Succ Zero)))(r:derives G (pre (p 0)(p 5)n x y len)):derives G (pass p n x y).
Proof.
 eapply (ArithmeticGuardedSweepRemainder.from_prefix G p n x y len Zero _ e r).
 intros J f m z step suffix;rewrite ArithmeticParallelPassObservation.actual_rename.
 pose (same:=ArithmeticGradedSourceRemainder.ends _ _ _ _ _ _ Zero (eq_reflexivity _ _) suffix). eapply ArithmeticFactTransport.transport;[|exact step];repeat first [split|exact tt|apply eq_reflexivity|exact same].
Defined.
Definition table G p n x y len L (e:derives G (Eq len (Succ Zero)))(h:derives G (hist (p 0)(p 5)n x y len L)):derives G (pass p n x y).
Proof. eapply named;[exact e|eapply ArithmeticLambdaWorkerProfile.prefix_value;exact h]. Defined.
End ArithmeticGuardedUnitHistory.
Print Assumptions ArithmeticGuardedUnitHistory.named.
