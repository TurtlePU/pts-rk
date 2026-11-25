(** At positive root grade at most one, the selected history records an
    ordinary substitution followed by exactly one greedy parallel pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticMaximumFunctionality
 ArithmeticFormulaActions ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticLambdaWorkerProfile
 ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticGuardedArgumentEndpoint ArithmeticTypedSourceParallelContractum ArithmeticBoundedDigitSubstitution ArithmeticFactTransport
 ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticCheckerProgram.
Module ArithmeticFusedOuterSourcePass.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation actual:=ArithmeticParallelPassObservation.actual. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Definition grade G i j av (mx:derives G (ArithmeticMaximumFunctionality.view (Succ i) j av))(small:derives G (Le av one)):
 derives G (Eq av one).
Proof. apply ArithmeticMaximumFunctionality.antisymmetric;[exact small|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|eapply and_left;exact mx]]. Defined.
Definition history G q n y z r L (at_one:derives G (Eq r one))(rows:derives G (hist (q 0)(q 5) n y z r L)):
 derives G (actual q n y z).
Proof.
 pose (cfg:=ArithmeticParallelHistoryInvariantSyntax.Config (q 0)(q 5) n L r z (ArithmeticParallelHistoryInvariantSyntax.Pinned z)).
 pose proof (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ rows) as last.
 pose proof (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ rows) as final.
 eapply (ArithmeticParallelHistoryInvariant.open_previous G cfg Zero y);[eapply right_equality;[apply symmetry;exact at_one|apply reflexive]|
 exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ rows)|
 exact (ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _ at_one last)|].
 intros J f m v digit pass;rewrite ArithmeticParallelPassObservation.actual_rename.
 pose proof (m _ final) as hd;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in hd.
 pose proof (ArithmeticNormalHistoryTraversal.digit_unique J _ _ Zero v (rn f z) digit hd) as eq.
 eapply (ArithmeticFactTransport.transport J _ _ ArithmeticCheckerProgram.Context [rn f n;rn f y;v] [rn f n;rn f y;rn f z]);
 [repeat first [exact eq|apply eq_reflexivity|split|exact tt]|exact pass].
Defined.
Definition pass G q n y z r (at_one:derives G (Eq r one))(run:derives G (prefix (q 0)(q 5)n y z r)):
 derives G (actual q n y z).
Proof.
 eapply ex_elim;[exact run|];unfold shift_formula;rewrite ArithmeticParallelPassObservation.actual_rename.
 eapply history;[apply under;exact (renaming _ _ S at_one)|eapply and_right;apply here].
Defined.
Definition observe G q n t U L r z X (at_one:derives G (Eq r one))(selected:derives G (next q n t U L r z))
 (use:forall J f y,ArithmeticFusedZeroFrameWitnesses.move G J f->
 derives J (contracted (ren f q)(rn f t)(rn f U)y)->derives J (actual (ren f q)(rn f n)y(rn f z))->
 derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact selected|];intros J f y m v.
 apply (use J f y m);[eapply and_left;eapply and_right;exact v|eapply pass;[exact (m _ at_one)|eapply and_right;eapply and_right;exact v]].
Defined.
End ArithmeticFusedOuterSourcePass.
Print Assumptions ArithmeticFusedOuterSourcePass.observe.
