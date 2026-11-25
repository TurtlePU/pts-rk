(** Every digit which is a product determines two histories ending in the
    components of the same terminal digit. Both histories use the same
    auxiliary pass table, including when a normal child was skipped. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticCallBounds ArithmeticLambdaWorkerProfile ArithmeticSourceModelWitnesses ArithmeticGreedyProjectionObserver ArithmeticGreedyProductSlices ArithmeticGreedyProductSliceSyntax.
Module ArithmeticGreedyProductProjectionStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGreedyProductSliceSyntax.ArithmeticGreedyProductSliceSyntax.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nz:=ArithmeticGreedyProjectionObserver.model_at.
Local Abbreviation rr:=ArithmeticNormalHistorySyntax.rows.
Local Definition config (p:nat->term):=(ArithmeticParallelHistoryInvariantSyntax.Config (p 0) (p 5) (p 10) (p 11) (p 12) (p 13) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero)).
Record support G (p:nat->term):=Support {
 old_graph:derives G (frame p);
 next_graph:derives G (nz p (p 8) (p 9));
 length_bound:derives G (Le (p 12) (p 0));
 history_rows:derives G (rr (p 0) (p 5) (p 10) (p 11) (p 12));
 end_digit:derives G (dig p Zero (p 13)) }.
Arguments old_graph {G p} _.
Arguments next_graph {G p} _.
Arguments length_bound {G p} _.
Arguments history_rows {G p} _.
Arguments end_digit {G p} _.
Lemma dig_rename p i a f:rename_formula f (dig p i a)=dig (ren f p) (rename_term f i) (rename_term f a).
Proof. unfold dig;apply ArithmeticBoundedDigitSubstitution.bounded_digit_rename. Qed.
Definition lift G p K f (m:ext G K f) (F:support G p):support K (ren f p).
Proof.
 constructor.
 - rewrite <-frame_rename;apply m,old_graph;exact F.
 - pose proof (m _ (next_graph F)) as H;rewrite ArithmeticGreedyProjectionObserver.model_rename in H;exact H.
 - exact (m _ (length_bound F)).
 - pose proof (m _ (history_rows F)) as H;rewrite ArithmeticNormalHistorySyntax.rows_rename in H;exact H.
 - pose proof (m _ (end_digit F)) as H;rewrite dig_rename in H;exact H.
Defined.
Module Binder.
Section Constructors.
Variable abstraction:bool.
Local Abbreviation mode:=(ArithmeticParallelPassNodeView.binder_kind abstraction).
Local Abbreviation symbol:=(tag mode).
Definition base G p (F:support G p):derives G ((ArithmeticGreedyProductSliceSyntax.Binder.row symbol) p Zero).
Proof.
 apply (ArithmeticGreedyProductSliceSyntax.Binder.introduce_row symbol);intros K f m a b ca cb I D;eapply (ArithmeticGreedyProductSlices.Binder.zero symbol);[exact ca|exact cb|].
 eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact (end_digit (lift G p K f m F))|exact D].
Defined.
Definition node G p i A B u a b (F:support G p) (H:derives G ((ArithmeticGreedyProductSliceSyntax.Binder.row symbol) p i))
 (I:derives G (Le (Succ i) (p 12))) (D:derives G (dig p i u))
 (X:derives G (obs p (p 10) A a)) (Y:derives G (obs p (Succ (p 10)) B b)) (E:derives G (Eq u (binary symbol a b))):derives G ((ArithmeticGreedyProductSliceSyntax.Binder.output symbol) p (Succ i) A B).
Proof.
 pose proof (ArithmeticGreedyProjectionObserver.covers G p (p 8)) as c.
 eapply (ArithmeticGreedyProductSlices.Binder.prepend symbol);[|exact (ArithmeticGreedyProjectionObserver.realize G p (p 8) (p 9) _ _ _ (old_graph F) (next_graph F) X)|exact (ArithmeticGreedyProjectionObserver.realize G p (p 8) (p 9) _ _ _ (old_graph F) (next_graph F) Y)|].
 - eapply transitive;[exact I|eapply transitive;[exact (length_bound F)|exact (and_right _ _ _ (and_right _ _ _ c))]].
 - eapply ((ArithmeticGreedyProductSliceSyntax.Binder.use symbol) G p i a b H);[eapply transitive;[exact (ArithmeticParallelPassViewSyntax.field _ p _ _ _ 2 X)|exact (and_left _ _ _ (and_right _ _ _ c))]|eapply transitive;[exact (ArithmeticParallelPassViewSyntax.field _ p _ _ _ 2 Y)|exact (and_left _ _ _ (and_right _ _ _ c))]|apply ArithmeticCallBounds.forget_successor;exact I|].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[exact E|exact D].
Defined.
Definition from_view G p i A B u (F:support G p) (H:derives G ((ArithmeticGreedyProductSliceSyntax.Binder.row symbol) p i))
 (I:derives G (Le (Succ i) (p 12))) (D:derives G (dig p i u))
 (V:derives G (ArithmeticParallelPassViewSyntax.view p mode (p 10) A B u)):derives G ((ArithmeticGreedyProductSliceSyntax.Binder.output symbol) p (Succ i) A B).
Proof.
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact V|];intros K f m a b T;rewrite (ArithmeticGreedyProductSliceSyntax.Binder.output_rename symbol).
 pose proof (m _ H) as h;rewrite (ArithmeticGreedyProductSliceSyntax.Binder.row_rename symbol) in h;pose proof (m _ D) as d;rewrite dig_rename in d.
 eapply (node K (ren f p) (rename_term f i) _ _ (rename_term f u) a b (lift G p K f m F) h (m _ I) d);[eapply and_left;exact T|destruct abstraction;eapply and_left;eapply and_right;exact T|destruct abstraction;do 2 eapply and_right;exact T].
Defined.
Definition previous G p i A B (F:support G p) (H:derives G ((ArithmeticGreedyProductSliceSyntax.Binder.row symbol) p i))
 (I:derives G (Le (Succ i) (p 12))) (D:derives G (dig p (Succ i) (binary symbol A B))):derives G ((ArithmeticGreedyProductSliceSyntax.Binder.output symbol) p (Succ i) A B).
Proof.
 eapply (ArithmeticParallelHistoryInvariant.open_previous G (config p) i (binary symbol A B));[exact I|exact (history_rows F)|exact D|]. intros K f m u du pu;rewrite (ArithmeticGreedyProductSliceSyntax.Binder.output_rename symbol).
 pose proof (m _ H) as h;rewrite (ArithmeticGreedyProductSliceSyntax.Binder.row_rename symbol) in h;pose (F1:=lift G p K f m F).
 eapply (from_view K (ren f p) (rename_term f i) _ _ u F1 h (m _ I) du).
 apply ArithmeticParallelPassNodeView.node;[exact (old_graph F1)|apply or_right].
 change (derives K (actual (ren f p) (ren f p 10) (rename_term f (binary symbol A B)) u)) in pu;rewrite binary_rename in pu;exact pu.
Defined.
Definition successor G p i (F:support G p) (H:derives G ((ArithmeticGreedyProductSliceSyntax.Binder.row symbol) p i)):derives G ((ArithmeticGreedyProductSliceSyntax.Binder.row symbol) p (Succ i)).
Proof. apply (ArithmeticGreedyProductSliceSyntax.Binder.introduce_row symbol);intros K f m a b ca cb I D;pose proof (m _ H) as h;rewrite (ArithmeticGreedyProductSliceSyntax.Binder.row_rename symbol) in h;eapply (previous K (ren f p) (rename_term f i) a b (lift G p K f m F) h I D). Defined.
Theorem all_rows G p (F:support G p):derives G (All ((ArithmeticGreedyProductSliceSyntax.Binder.pred symbol) p)).
Proof. apply induct;[apply (ArithmeticGreedyProductSliceSyntax.Binder.bounded_row symbol)|rewrite (ArithmeticGreedyProductSliceSyntax.Binder.inst_row symbol);apply base;exact F|rewrite (ArithmeticGreedyProductSliceSyntax.Binder.next_row symbol);apply all_intro,imp_intro,successor;[apply (lift G p);[apply ArithmeticSourceModelWitnesses.under_binder|exact F]|apply here]]. Qed.
Definition at_row G p i (F:support G p):derives G ((ArithmeticGreedyProductSliceSyntax.Binder.row symbol) p i).
Proof. rewrite <-(ArithmeticGreedyProductSliceSyntax.Binder.inst_row symbol);eapply all_elim;exact (all_rows G p F). Defined.
End Constructors.
End Binder.
Definition base:=Binder.base false.
Definition node:=Binder.node false.
Definition from_view:=Binder.from_view false.
Definition previous:=Binder.previous false.
Definition successor:=Binder.successor false.
Definition all_rows:=Binder.all_rows false.
Definition at_row:=Binder.at_row false.
End ArithmeticGreedyProductProjectionStep.
Print Assumptions ArithmeticGreedyProductProjectionStep.all_rows.
