(** Concatenate the original contextual contractions of the successive greedy
    sweeps of an arbitrary coded history. The observer for all rows is fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticMultiplicationOrder ArithmeticDigitBounds ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedDigits ArithmeticNormalHistorySyntax
 ArithmeticNormalHistoryConstructors ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryNodeSyntax ArithmeticGreedyWalkBudget
 ArithmeticGreedyWalkWitness ArithmeticGreedyWalkCombine ArithmeticGreedyWalkGraft ArithmeticGreedyWalkSyntax
 ArithmeticGreedyWalkInduction ArithmeticGreedySweepHistorySyntax ArithmeticParallelPassObservation ArithmeticOriginalStepProgram
 ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGreedySweepHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticGreedySweepHistorySyntax.ArithmeticGreedySweepHistorySyntax.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Local Abbreviation certificate:=ArithmeticGreedyWalkWitness.certificate.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Local Abbreviation region:=ArithmeticGreedyWalkWitness.width.
Definition source_bound G p x y (H:derives G (pass p (p 8) x y)):derives G (Le x (p 0)).
Proof. apply reflects;exact (field_bound G (p 5) (Succ (p 0)) Context [p 8;x;y] 1 H). Defined.
Definition chunk G p i x y (M:derives G (models p)) (E:derives G (pass p (p 8) x y))
 (I:derives G (Le (Succ i) (p 11))) (T:derives G (path p i y)) (C:derives G (certificate p (p 8) x y)):
 derives G (path p (Succ i) x).
Proof.
 pose proof (source_bound G p x y E) as X.
 assert (Room:derives G (Le (region p x) (carrier p))) by
 (eapply transitive;[apply ArithmeticGreedyWalkBudget.monotone;exact X|apply ArithmeticAdditionCancellation.extend_right]).
 assert (Cost:derives G (Le (Add (fee p i) x) (fee p (Succ i)))) by
 (eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|apply ArithmeticAdditionOrder.right_monotone;exact X]).
 assert (Budget:derives G (Le (Add (fee p i) x) (carrier p))) by
 (eapply transitive;[exact Cost|];eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone;exact I|];
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]).
 eapply ArithmeticGreedyWalkCombine.enlarge;[exact Cost|].
 eapply (ArithmeticGreedyWalkWitness.open _ _ _ _ _ _ C);intros K f m Q Local Prefix;rewrite ArithmeticNormalHistorySyntax.result_rename.
 pose (q:=ren f p).
 pose proof (m _ T) as tail;rewrite path_rename in tail.
 eapply (ArithmeticGreedyWalkCombine.combine K ArithmeticGreedyWalkSyntax.Keep (region q (rename_term f x)) Q (q 8) (rename_term f x) (rename_term f y) (rename_term f x)
    (carrier q) (q 13) (q 8) Zero (q 10) (fee q (rename_term f i)));[exact Prefix|exact tail|exact (m _ Budget)|].
 intros J g h a b edge;cbn [ArithmeticGreedyWalkCombine.values ArithmeticGreedyWalkSyntax.lift] in edge|-*.
 pose proof (h _ Local) as small;rewrite ArithmeticGreedyWalkWitness.original_rename in small.
 pose proof (h _ (m _ M)) as mm;rewrite !models_rename in mm.
 eapply ArithmeticGreedyWalkGraft.rebase;[exact (h _ (m _ Room))|exact small|exact (and_right _ _ _ mm)|exact edge].
Defined.
Definition config (p:nat->term):=ArithmeticParallelHistoryInvariantSyntax.Config (p 0) (p 5) (p 8) (p 12) (p 11) (p 10) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Definition initial G p (H:derives G (trace p)):derives G (level p Zero).
Proof.
 apply build;intros K f m z I D. pose (q:=ren f p).
 pose proof (m _ H) as h;rewrite trace_rename in h.
 pose proof (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h) as e.
 pose proof (ArithmeticNormalHistoryTraversal.digit_unique _ (q 12) (Succ (q 0)) Zero z (q 10) D e) as EQ.
 eapply ArithmeticNormalHistoryConstructors.stopped;[exact EQ|].
 eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ e)|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition next G p i (M:derives G (models p)) (H:derives G (trace p)) (P:derives G (level p i)):derives G (level p (Succ i)).
Proof.
 apply build;intros K f m z I D. pose (q:=ren f p);pose (a:=rename_term f i).
 pose proof (m _ H) as tr;rewrite trace_rename in tr.
 eapply (ArithmeticParallelHistoryInvariant.open_previous K (config q) a z);[exact I|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ tr)|exact D|].
 intros J g h y Dy E;rewrite path_rename.
 pose (r:=ren g q);pose proof (h _ (m _ P)) as prev;rewrite !level_rename in prev.
 pose proof (h _ (m _ M)) as mm;rewrite !models_rename in mm.
 eapply (chunk J r (rename_term g a) _ y);[exact mm|exact E|exact (h _ I)|
 eapply use;[exact prev|apply ArithmeticCallBounds.forget_successor;exact (h _ I)|exact Dy]|].
 eapply ArithmeticGreedyWalkInduction.serialize;[eapply and_left;exact mm|apply or_right;exact E].
Defined.
Theorem serialize G p (M:derives G (models p)) (H:derives G (trace p)):derives G (path p (p 11) (p 9)).
Proof.
 assert (A:derives G (All (property p))).
 {apply induct;[apply level_bounded|rewrite inst_property;apply initial;exact H|rewrite next_property;apply all_intro,imp_intro].
  pose proof (renaming _ _ S M) as mm;rewrite models_rename in mm;pose proof (renaming _ _ S H) as hh;rewrite trace_rename in hh.
  apply next;[apply under;exact mm|apply under;exact hh|apply here]. }
 pose proof (all_elim _ _ (p 11) A) as P;rewrite inst_property in P;exact (use G p _ _ P (reflexive _ _) (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ H)).
Qed.
End ArithmeticGreedySweepHistory.
Print Assumptions ArithmeticGreedySweepHistory.serialize.
