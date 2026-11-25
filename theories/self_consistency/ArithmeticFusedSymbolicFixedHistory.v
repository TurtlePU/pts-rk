(** Projecting a retained binder uses the same finite pass table and the
    same sweep length. A zero-length input needs only the literal digit
    range. Nonzero rows pay both children out of the actual parent query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticFormulaActions ArithmeticDigitConstructors
 ArithmeticBoundedDigits ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryConstructors ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalHistoryTraversal
 ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallBounds ArithmeticFusedSymbolicFixedPass ArithmeticFusedSymbolicFixedSlice
 ArithmeticParallelPassObservation ArithmeticParallelPassNodeView ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeAgreement ArithmeticParallelHistoryInvariantSyntax
 ArithmeticParallelHistoryInvariant ArithmeticGreedyProductProjection ArithmeticGreedyProductSlices ArithmeticGreedyProductProjectionStep ArithmeticLambdaWorkerProfile
 ArithmeticSourceModelWitnesses ArithmeticGreedyProductExposure ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticTreeCodes.
Module ArithmeticFusedSymbolicFixedHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation dig:=ArithmeticFusedSymbolicFixedSlice.dig.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation fs:=ArithmeticFusedSymbolicFixedSlice.row.
Local Abbreviation out:=ArithmeticFusedSymbolicFixedSlice.output. Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram.query.
Definition singleton_digit G M t (b:derives G (Le (Succ t)(Exp(width M)))):derives G (digit t (width M) Zero t).
Proof.
 eapply (ArithmeticDigitConstructors.bounded_introduce G t (width M) Zero t t Zero Zero).
 - apply symmetry;eapply transitivity;[apply arithmetic,addition_zero|]. eapply transitivity;[apply multiplication_left,ArithmeticNormalHistoryConstructors.zero_power|].
   eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
 - eapply right_equality;[apply symmetry,ArithmeticNormalHistoryConstructors.zero_power|apply reflexive].
 - apply symmetry;eapply transitivity;[apply addition_left;apply arithmetic,multiplication_zero|apply ArithmeticAdditionOrder.left_zero].
 - exact b.
Defined.
Definition single G M Q n t (b:derives G (Le (Succ t)(Exp(width M)))):derives G (history M Q n t t Zero t).
Proof. unfold history;apply and_intro;[apply zero|apply and_intro;[unfold limit;eapply right_equality;[apply exponential,symmetry,ArithmeticMultiplicationLaws.one_right|exact b]|
 apply and_intro;[apply singleton_digit;exact b|apply and_intro;[apply singleton_digit;exact b|apply ArithmeticStrongInduction.past_zero]]]]. Defined.
Definition bounds G (p:nat->term) i tag a b (d:derives G (dig p i (binary tag a b))):derives G (And (Le (Succ a)(Exp(Succ(p 0))))(Le (Succ b)(Exp(Succ(p 0))))).
Proof. pose (pay:=ArithmeticNormalHistoryNodeSyntax.digit_range G (p 11)(Succ(p 0)) i (binary tag a b) d).
 apply and_intro;eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticBinaryConstructors.first_bound|exact pay|apply ArithmeticBinaryConstructors.second_bound|exact pay]. Defined.
Definition support (p:nat->term):=And (frame p)(And (Le (p 12)(p 0))(And (rows (p 0)(p 5)(p 10)(p 11)(p 12))(dig p Zero (p 13)))).
Lemma support_ren p f:rename_formula f (support p)=support (ren f p).
Proof. unfold support;cbn [rename_formula];rewrite frame_rename,rows_rename,ArithmeticGreedyProductProjectionStep.dig_rename;reflexivity. Qed.
Section Retained.
Variable lam0:bool.
Local Abbreviation mode:=(ArithmeticParallelPassNodeView.binder_kind lam0). Local Abbreviation tag0:=(ArithmeticBinaryConstructors.tag mode).
Local Abbreviation cfg p:=(ArithmeticParallelHistoryInvariantSyntax.Config (p 0)(p 5)(p 10)(p 11)(p 12)(p 13)(ArithmeticParallelHistoryInvariantSyntax.Pinned Zero)).
Definition base G p (s:derives G (support p)):derives G (fs tag0 p Zero).
Proof.
 apply ArithmeticFusedSymbolicFixedSlice.introduce_row;intros J f m a b ca cb i d. pose proof (m _ s) as mm;rewrite support_ren in mm.
 pose (e:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mm))) d).
 pose (ab:=bounds J (ren f p) Zero tag0 a b d).
 pose (lhs:=single J (ren f p 0)(ren f p 5)(ren f p 10) a (and_left _ _ _ ab)).
 pose (rhs:=single J (ren f p 0)(ren f p 5)(Succ(ren f p 10)) b (and_right _ _ _ ab)).
 eapply (ArithmeticGreedyProductProjection.Binder.pack tag0 J _ _ _ _ _ _ Zero a b a b);
 [exact (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ lhs)|exact (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ rhs)|
 exact (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ lhs)|exact (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ rhs)|
 apply and_intro;[exact e|apply and_intro;assumption]].
Qed.
Definition at_node G p i A B a b u (s:derives G (support p))(ih:derives G (fs tag0 p i))(fit:derives G (Le (Succ i)(p 12)))
 (parent:derives G (actual p (p 10)(binary tag0 A B) u))(d:derives G (dig p i u))(e:derives G (Eq u (binary tag0 a b)))
 (left:derives G (obs p (p 10) A a))(right:derives G (obs p (Succ(p 10))B b)):derives G (out tag0 p (Succ i) A B).
Proof.
 assert (p0:derives G (actual p (p 10)(binary tag0 A B)(binary tag0 a b))).
 { eapply ArithmeticFactTransport.transport;[|exact parent];repeat first [split|exact tt|apply eq_reflexivity|exact e]. }
 pose (pay:=ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ p0)).
 pose (mp:=and_left _ _ _ s). pose (d0:=ArithmeticLambdaWorkerProfile.digit_value _ _ _ _ _ _ e d).
 pose (ab:=bounds G p i tag0 a b d0).
 eapply (ArithmeticGreedyProductSlices.Binder.prepend tag0).
 - eapply ArithmeticOrderDeductions.transitive;[exact fit|exact (and_left _ _ _ (and_right _ _ _ s))].
 - eapply ArithmeticFusedSymbolicFixedPass.realize;[exact mp|exact left|eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticFusedSymbolicFixedPass.first|exact pay]].
 - eapply ArithmeticFusedSymbolicFixedPass.realize;[exact mp|exact right|eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticFusedSymbolicFixedPass.second|exact pay]].
 - eapply ArithmeticFusedSymbolicFixedSlice.use;[exact ih|apply ArithmeticCallBounds.forget_successor;exact (and_left _ _ _ ab)|
 apply ArithmeticCallBounds.forget_successor;exact (and_right _ _ _ ab)|apply ArithmeticCallBounds.forget_successor;exact fit|exact d0].
Qed.
Definition previous G p i A B (s:derives G (support p))(ih:derives G (fs tag0 p i))(fit:derives G (Le (Succ i)(p 12)))
 (d:derives G (dig p (Succ i)(binary tag0 A B))):derives G (out tag0 p (Succ i) A B).
Proof.
 eapply (ArithmeticParallelHistoryInvariant.open_previous G (cfg p) i (binary tag0 A B));[exact fit|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ s)))|exact d|].
 intros J f m u digit0 pass0;rewrite ArithmeticFusedSymbolicFixedSlice.output_rename. change (derives J (actual (ren f p)(ren f p 10)(rn f (binary tag0 A B))u)) in pass0;
 rewrite ArithmeticBinaryConstructors.binary_rename in pass0. pose proof (m _ s) as ms;rewrite support_ren in ms.
 pose (view:=ArithmeticParallelPassNodeView.node J (ren f p) mode (ren f p 10)(rn f A)(rn f B) u (and_left _ _ _ ms)(or_right _ _ _ pass0)).
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact view|]. intros K g move a b step;rewrite ArithmeticFusedSymbolicFixedSlice.output_rename.
 pose proof (move _ (m _ ih)) as ih0;rewrite !ArithmeticFusedSymbolicFixedSlice.row_rename in ih0.
 pose proof (move _ ms) as ms0;rewrite support_ren in ms0. pose proof (move _ pass0) as pass1;rewrite actual_rename,ArithmeticBinaryConstructors.binary_rename in pass1.
 change (derives J (dig (ren f p) (rn f i) u)) in digit0;pose proof (move _ digit0) as d0;rewrite ArithmeticGreedyProductProjectionStep.dig_rename in d0.
 eapply (at_node K (ren g (ren f p))(rn g (rn f i))(rn g (rn f A))(rn g (rn f B))a b (rn g u));
 [exact ms0|exact ih0|exact (move _ (m _ fit))|exact pass1|exact d0|destruct lam0;do 2 eapply and_right;exact step|
 eapply and_left;exact step|destruct lam0;eapply and_left;eapply and_right;exact step].
Qed.
Definition successor G p i (s:derives G (support p))(ih:derives G (fs tag0 p i)):derives G (fs tag0 p (Succ i)).
Proof. apply ArithmeticFusedSymbolicFixedSlice.introduce_row;intros K f m a b ca cb fit d;pose proof (m _ ih) as ii;rewrite ArithmeticFusedSymbolicFixedSlice.row_rename in ii.
 pose proof (m _ s) as ms;rewrite support_ren in ms;eapply previous;[exact ms|exact ii|exact fit|exact d]. Defined.
Definition all_rows G p (s:derives G (support p)):derives G (All (ArithmeticFusedSymbolicFixedSlice.pred tag0 p)).
Proof. apply induct;[apply ArithmeticFusedSymbolicFixedSlice.bounded_row|rewrite ArithmeticFusedSymbolicFixedSlice.inst_row;apply base;exact s|
 rewrite ArithmeticFusedSymbolicFixedSlice.next_row;apply all_intro,imp_intro,successor;[rewrite <-support_ren;apply under,renaming;exact s|apply here]]. Qed.
Definition project G p n A B z r L (m:derives G (frame p))(h:derives G (history (p 0)(p 5)n (binary tag0 A B) z r L)):
 derives G (ArithmeticGreedyProductProjection.Binder.projected tag0 (p 0)(p 5)n A B z r).
Proof.
 pose (s:=ArithmeticGreedyProductExposure.slots p n L r z A B (p 5)).
 assert (ms:derives G (support s)) by (unfold support;apply and_intro;[exact m|apply and_intro;[exact (length_bound _ _ _ _ _ _ _ _ h)|
 apply and_intro;[exact (trace_rows _ _ _ _ _ _ _ _ h)|exact (initial _ _ _ _ _ _ _ _ h)]]]).
 pose (all0:=all_rows G s ms). pose proof (all_elim _ _ r all0) as row0;rewrite ArithmeticFusedSymbolicFixedSlice.inst_row in row0.
 pose (d:=last _ _ _ _ _ _ _ _ h). pose (ab:=bounds G s r tag0 A B d). eapply (ArithmeticFusedSymbolicFixedSlice.use tag0 G s r A B);
 [exact row0|apply ArithmeticCallBounds.forget_successor;exact (and_left _ _ _ ab)|apply ArithmeticCallBounds.forget_successor;exact (and_right _ _ _ ab)|apply reflexive|exact d].
Qed.
End Retained.
End ArithmeticFusedSymbolicFixedHistory.
Print Assumptions ArithmeticFusedSymbolicFixedHistory.project.
