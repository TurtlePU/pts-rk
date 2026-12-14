(** One actual terminal edge of a nonempty reverse-digit history. Only the
    predecessor digit is fresh; its successor is the original endpoint. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows
 ArithmeticNormalHistoryTraversal ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation.
Module ArithmeticGuardedApplicationLast.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation one:=(Succ Zero).
Definition edge p n L t u:=And (digit L (Succ(p 0))one t)(actual p n t u).
Lemma edge_ren p n L t u f:rename_formula f (edge p n L t u)=edge (ren f p)(rn f n)(rn f L)(rn f t)(rn f u).
Proof. unfold edge;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,actual_rename;reflexivity. Qed.
Definition open_last G p n y u r L X (s:derives G (hist (p 0)(p 5)n y u r L))(positive:derives G (Le one r))
 (go:forall J f,mv G J f->forall t,derives J (edge (ren f p)(rn f n)(rn f L)t(rn f u))->derives J (rename_formula f X)):derives G X.
Proof.
 pose (row:=ArithmeticNormalHistoryRows.use_rows G (p 0)(p 5)n L r Zero (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ s) positive).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact row];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (p 0) F);pose (ds:=here C F) end.
 pose (f:=fun i=>2+i);apply (go _ f m (Var 1));apply and_intro;[eapply and_left;exact ds|].
 pose proof (m _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ s)) as e;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in e.
 pose (same:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ ds)) e).
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ ds))];repeat first [split|apply eq_reflexivity|exact same|exact tt].
Qed.
End ArithmeticGuardedApplicationLast.
Print Assumptions ArithmeticGuardedApplicationLast.open_last.
