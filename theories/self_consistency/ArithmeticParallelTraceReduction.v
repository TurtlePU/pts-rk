(** Read an existing pass history as one finite contextual beta reduction. This is a bounded object-language induction on the actual digits. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticCallBounds
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalStepProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticContextualBeta ArithmeticBetaFoldSyntax ArithmeticWorkerBodyParallelProgram ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTowerRowSyntax.
Module ArithmeticParallelTraceReduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBetaFoldSyntax.ArithmeticBetaFoldSyntax.
Local Abbreviation ren f:=(map_fields (rename_term f)).
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Record data G P Q R m T d:=Data {
 passes:derives G (ArithmeticWorkerBodyParallelProgram.model (limit P) R m T d Q);
 reductions:derives G (ArithmeticContextualBeta.model (ceiling (limit P)) R m T d (graph P));
 depth_bound:derives G (Le (depth P) (pool (limit P)));
 final_bound:derives G (Le (final P) (pool (limit P)));
 first_digit:derives G (observation P Zero (final P));
 chain:derives G (ArithmeticNormalHistorySyntax.rows (limit P) Q (depth P) (table P) (length P))}.
Arguments passes {G P Q R m T d} _.
Arguments reductions {G P Q R m T d} _.
Arguments depth_bound {G P Q R m T d} _.
Arguments final_bound {G P Q R m T d} _.
Arguments first_digit {G P Q R m T d} _.
Arguments chain {G P Q R m T d} _.
Definition lift G P Q R m T d K f (l:ArithmeticSourceModelWitnesses.extends G K f) (H:data G P Q R m T d):
 data K (ren f P) (rename_term f Q) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f d).
Proof. destruct H as [A B C D E F];constructor.
 - pose proof (l _ A) as A1;rewrite ArithmeticWorkerBodyParallelProgram.model_rename in A1;exact A1.
 - pose proof (l _ B) as B1;rewrite ArithmeticContextualBeta.model_rename,ceiling_rename in B1;exact B1.
 - exact (l _ C).
 - exact (l _ D).
 - pose proof (l _ E) as E1;rewrite obs_ren in E1;exact E1.
 - pose proof (l _ F) as F1;rewrite ArithmeticNormalHistorySyntax.rows_rename in F1;exact F1.
Defined.
Definition base G P Q R m T d x (H:data G P Q R m T d) (D:derives G (observation P Zero x)):derives G (output P x).
Proof. eapply equal_input;[eapply ArithmeticTowerRowSyntax.digit_unique;[exact (first_digit H)|exact D]|].
 eapply ArithmeticContextualBeta.refl;[exact (reductions H)|apply room;[exact (depth_bound H)|exact (final_bound H)|exact (final_bound H)]]. Defined.
Definition step G P Q R m T d i x a b (H:data G P Q R m T d) (A:derives G (at_time P i)) (L:derives G (Le (Succ i) (length P)))
 (D:derives G (observation P (Succ i) x)) (E:derives G (ArithmeticNormalHistorySyntax.pair (limit P) Q (depth P) (table P) i a b)):derives G (output P x).
Proof.
 assert (F:derives G (pass (limit P) Q (depth P) a b)) by (do 2 eapply and_right;exact E).
 assert (U:derives G (Le a (limit P))) by (exact (ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G Q (Succ (limit P)) ArithmeticCheckerProgram.Context [depth P;a;b] 1 F))).
 assert (V:derives G (Le b (limit P))) by (exact (ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G Q (Succ (limit P)) ArithmeticCheckerProgram.Context [depth P;a;b] 2 F))).
 eapply equal_input;[eapply ArithmeticTowerRowSyntax.digit_unique;[eapply and_left;exact E|exact D]|].
 eapply ArithmeticContextualBeta.compose;[exact (reductions H)|apply room;[exact (depth_bound H)|eapply transitive;[exact U|apply ArithmeticAdditionCancellation.extend_right]|exact (final_bound H)]|
 eapply ArithmeticContextualBeta.from_pass;[apply carrier|exact (passes H)|exact (reductions H)|exact F]|
 eapply use;[exact A|exact V|apply ArithmeticCallBounds.forget_successor;exact L|eapply and_left;eapply and_right;exact E]].
Defined.
Definition positive G P Q R m T d i x (H:data G P Q R m T d) (A:derives G (at_time P i)) (L:derives G (Le (Succ i) (length P)))
 (D:derives G (observation P (Succ i) x)):derives G (output P x).
Proof.
 pose proof (ArithmeticNormalHistoryRows.use_rows _ _ _ _ _ _ _ (chain H) L) as row.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact row];unfold raise;rewrite output_ren.
 match goal with |-derives ?K _=>
 assert (mv:ArithmeticSourceModelWitnesses.extends G K (fun j=>2+j)) by apply ArithmeticSourceModelWitnesses.under_block;
 pose proof (mv _ A) as A1;rewrite time_ren in A1;pose proof (mv _ D) as D1;rewrite obs_ren in D1;
 eapply step;[exact (lift _ _ _ _ _ _ _ _ _ mv H)|exact A1|exact (mv _ L)|exact D1|apply here] end.
Defined.
Definition initial G P Q R m T d (H:data G P Q R m T d):derives G (at_time P Zero).
Proof. apply all_intro,imp_intro,imp_intro,imp_intro.
 match goal with |-derives ?K _=>assert (mv:ArithmeticSourceModelWitnesses.extends G K Datatypes.S) by (intros F F0;do 3 apply under;exact (renaming _ _ _ F0));
 eapply base;[exact (lift _ _ _ _ _ _ _ _ _ mv H)|apply here] end. Defined.
Definition advance G P Q R m T d i (H:data G P Q R m T d) (A:derives G (at_time P i)):derives G (at_time P (Succ i)).
Proof. apply all_intro,imp_intro,imp_intro,imp_intro.
 match goal with |-derives ?K _=>assert (mv:ArithmeticSourceModelWitnesses.extends G K Datatypes.S) by (intros F F0;do 3 apply under;exact (renaming _ _ _ F0));
 pose proof (mv _ A) as A1;rewrite time_ren in A1;eapply positive;[exact (lift _ _ _ _ _ _ _ _ _ mv H)|exact A1|apply under,here|apply here] end. Defined.
Definition all_times G P Q R m T d (H:data G P Q R m T d):derives G (All (property P)).
Proof. apply induct;[apply property_bounded|rewrite property_inst;eapply initial;exact H|].
 apply all_intro,imp_intro;rewrite property_next;eapply advance;[eapply lift;[apply ArithmeticSourceModelWitnesses.under_binder|exact H]|apply here]. Defined.
Theorem collapse G V Q Z R m T d n x y r L (M:derives G (ArithmeticWorkerBodyParallelProgram.model V R m T d Q))
 (K:derives G (ArithmeticContextualBeta.model (ceiling V) R m T d Z)) (N:derives G (Le n V)) (X:derives G (Le x V))
 (Y:derives G (Le y (ArithmeticNormalHistorySyntax.storage V))) (H:derives G (ArithmeticNormalHistorySyntax.history V Q n x y r L)):
 derives G (pass (ceiling V) Z n x y).
Proof. pose (P:=Parameters V Z n L r y).
 assert (D:data G P Q R m T d).
 {constructor;[exact M|exact K|eapply transitive;[exact N|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact Y|apply ArithmeticDigitBounds.extend_left]|
 exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H)|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H)]. }
 pose proof (all_elim _ _ r (all_times _ _ _ _ _ _ _ D)) as A;rewrite property_inst in A.
 exact (use _ P r x A X (reflexive _ _) (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ H)).
Qed.
End ArithmeticParallelTraceReduction.
Print Assumptions ArithmeticParallelTraceReduction.collapse.
