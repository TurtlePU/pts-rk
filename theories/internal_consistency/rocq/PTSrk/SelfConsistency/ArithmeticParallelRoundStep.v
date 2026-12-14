(** Append a genuine contracted pass in front of an exact-length history, preserving its endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticCallBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTreeDeductions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration ArithmeticTermTowerBounds
 ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassShared ArithmeticParallelRoundResources ArithmeticParallelRoundSyntax ArithmeticNormalHistorySyntax
 ArithmeticNormalHistoryConstructors ArithmeticWorkerBodyParallelProgram ArithmeticBoundedDigitSubstitution.
Module ArithmeticParallelRoundStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticParallelRoundResources.ArithmeticParallelRoundResources
 ArithmeticParallelRoundSyntax.ArithmeticParallelRoundSyntax.
Local Abbreviation ren f:=(map_fields (rename_term f)).
Definition setup h M b T n (p:nat->term):=Parameters h M b T n (p 2) (p 4).
Definition bounded_fields G P r j w x (F:derives G (segment P)) (H:derives G (input P r j w x)):
 forall i,i<3->derives G (Le (value j w x i) (maximum P)).
Proof.
 assert (J:derives G (Le j (height P))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply and_left;exact H]).
 assert (W:derives G (Le w (maximum P))).
 { eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[exact F|exact J]|eapply and_left;eapply and_right;exact H]. }
 intros [|[|i]] S;cbn [value];[eapply transitive;[|exact W];eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply and_left;do 2 eapply and_right;exact H]|
 exact W|eapply transitive;[exact J|eapply and_left;exact F]].
Defined.
Definition length_room G P r j w x (F:derives G (segment P)) (H:derives G (input P r j w x)):derives G (Le r (runs (maximum P))).
Proof. eapply transitive;[apply rows|];eapply transitive;[eapply and_left;exact H|];eapply transitive;[eapply and_left;exact F|apply global_bound]. Defined.
Definition initial G P j w x (F:derives G (segment P)) (H:derives G (input P Zero j w x)):derives G (trace P x Zero).
Proof.
 assert (X:derives G (Le x (runs (maximum P)))) by (eapply transitive;[exact (bounded_fields _ _ _ _ _ _ F H 0 ltac:(lia))|apply global_bound]).
 eapply pack;[apply ArithmeticNormalHistoryConstructors.length_storage;exact X|apply ArithmeticNormalHistoryConstructors.singleton;exact X].
Defined.
Definition prepend G P x y r (Q:derives G (ArithmeticWorkerBodyParallelProgram.pass (runs (maximum P)) (graph P) (depth P) x y))
 (U:derives G (Le (Succ r) (runs (maximum P)))) (H:derives G (trace P y r)):derives G (trace P x (Succ r)).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (storage P) G _ Q) as Q1;unfold ArithmeticQuantifierBlocks.raise in Q1;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,runs_rename in Q1.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (storage P) G _ U) as U1;unfold ArithmeticQuantifierBlocks.raise in U1;cbn [rename_formula rename_term] in U1;rewrite runs_rename in U1.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise;rewrite trace_rename.
 eapply (pack _ _ _ (Var 1));[apply under;rewrite <-storage_rename;apply (ArithmeticClauseAssignments.variable_bound 2 (storage P) G 1);lia|].
 eapply ArithmeticNormalHistoryConstructors.extend;[apply here|apply under;exact U1|apply under;exact Q1].
Defined.
Definition successor_input G h M b T n p j w x r u
 (F:derives G (segment (setup h M b T n p))) (H:derives G (input (setup h M b T n p) (Succ r) j w x))
 (Y:derives G (ArithmeticParallelPassShared.item M p w n x u)):
 derives G (input (setup h M b T n p) r (ArithmeticTowerFixedIteration.advance 26 j) (ArithmeticTermTowerBounds.iterate 26 w) u).
Proof.
 assert (End:derives G (Le (last (ArithmeticTowerFixedIteration.advance 26 j) r) h)) by
 (eapply left_equality;[apply split_room|eapply and_left;exact H]).
 apply and_intro;[exact End|apply and_intro].
 - eapply jump;[exact F|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact End]|eapply and_left;eapply and_right;exact H].
 - apply and_intro;[do 2 eapply and_right;exact Y|eapply and_left;eapply and_right;exact Y].
Defined.
Definition successor G h M b T n p j w x r (R:derives G (ready M p)) (F:derives G (segment (setup h M b T n p)))
 (I:derives G (at_round (setup h M b T n p) r)) (H:derives G (input (setup h M b T n p) (Succ r) j w x)):
 derives G (trace (setup h M b T n p) x (Succ r)).
Proof.
 pose proof (ArithmeticParallelPassShared.sweep G M p w n x R (bounded_fields _ _ _ _ _ _ F H 1 ltac:(lia))
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as V.
 pose proof (renaming _ _ Datatypes.S F) as F1;rewrite segment_rename in F1.
 pose proof (renaming _ _ Datatypes.S H) as H1;rewrite input_rename in H1.
 pose proof (renaming _ _ Datatypes.S I) as I1;rewrite at_round_rename in I1.
 eapply ex_elim;[exact V|];unfold shift_formula;rewrite trace_rename.
 match goal with |-derives ?K _=>
 pose (P:=setup (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (acted Datatypes.S p));
 assert (F2:derives K (segment P)) by (apply under;exact F1);
 assert (H2:derives K (input P (Succ (shift_term r)) (shift_term j) (shift_term w) (shift_term x))) by (apply under;exact H1);
 assert (Y:derives K (ArithmeticParallelPassShared.item (shift_term M) (acted Datatypes.S p) (shift_term w) (shift_term n) (shift_term x) (Var 0))) by (eapply and_right;apply here);
 pose proof (successor_input _ _ _ _ _ _ _ _ _ _ _ _ F2 H2 Y) as K2;
 change (derives K (trace P (shift_term x) (Succ (shift_term r))));
 eapply prepend;[eapply and_left;exact Y|exact (length_room _ _ _ _ _ _ F2 H2)|eapply apply_round;[apply under;exact I1|exact K2|exact (bounded_fields _ _ _ _ _ _ F2 K2)]]
 end.
Defined.
End ArithmeticParallelRoundStep.
Print Assumptions ArithmeticParallelRoundStep.successor.
