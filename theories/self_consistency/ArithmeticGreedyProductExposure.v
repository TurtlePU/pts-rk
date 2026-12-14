From PTSrk.SelfConsistency Require Import ArithmeticParallelPassNodeView.
(** Project the supplied product history itself. An elementary pass observer
    above its input and normalized tables stores all the projected rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticGreedyProductProjection ArithmeticGreedyProjectionObserver ArithmeticGreedyProductSliceSyntax ArithmeticGreedyProductProjectionStep.
Module ArithmeticGreedyProductExposure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGreedyProductProjection.ArithmeticGreedyProductProjection.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation cap:=ArithmeticGreedyProjectionObserver.capacity.
Local Abbreviation graph:=ArithmeticGreedyProjectionObserver.graph.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition slots (p:nat->term) n L l y A B Z i:=match i with 8=>Add A B|9=>Z|10=>n|11=>L|12=>l|13=>y|_=>p i end.
Module Binder.
Section Constructors.
Variable abstraction:bool.
Local Abbreviation mode:=(ArithmeticParallelPassNodeView.binder_kind abstraction).
Local Abbreviation symbol:=(tag mode).
Theorem local G p n A B y l L Z (M:derives G (frame p)) (N:derives G (ArithmeticGreedyProjectionObserver.model_at p (Add A B) Z)) (H:derives G (hist (p 0) (p 5) n (binary symbol A B) y l L)):derives G ((ArithmeticGreedyProductProjection.Binder.projected symbol) (cap p (Add A B)) Z n A B y l).
Proof.
 set (s:=slots p n L l y A B Z).
 assert (F:ArithmeticGreedyProductProjectionStep.support G s).
 { constructor;[exact M|exact N|exact (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ H)|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H)|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H)]. }
 pose proof (and_left _ _ _ (ArithmeticGreedyProjectionObserver.covers G p (Add A B))) as c.
 eapply ((ArithmeticGreedyProductSliceSyntax.Binder.use symbol) G s l A B);[exact ((ArithmeticGreedyProductProjectionStep.Binder.at_row abstraction) G s l F)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact c]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact c]|apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact H].
Qed.
Theorem project G p n A B y l L X (M:derives G (frame p)) (H:derives G (hist (p 0) (p 5) n (binary symbol A B) y l L))
 (use:forall K f q,ext G K f->derives K (frame q)->derives K ((ArithmeticGreedyProductProjection.Binder.projected symbol) (q 0) (q 5) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f y) (rename_term f l))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticGreedyProjectionObserver.fresh G p (Add A B));intros K f Z m N;pose proof (m _ M) as mm;rewrite frame_rename in mm;pose proof (m _ H) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename,binary_rename in hh.
 eapply (use K f (graph (ren f p) (rename_term f (Add A B)) Z));[exact m|eapply ArithmeticGreedyProjectionObserver.new_frame;[exact mm|exact N]|eapply (local K (ren f p));[exact mm|exact N|exact hh]].
Qed.
End Constructors.
End Binder.
Definition local:=Binder.local false.
Definition project:=Binder.project false.
End ArithmeticGreedyProductExposure.
Print Assumptions ArithmeticGreedyProductExposure.project.
