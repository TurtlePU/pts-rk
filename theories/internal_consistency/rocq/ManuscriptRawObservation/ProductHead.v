(** Neither contextual step beneath an untyped product can produce an
    observation. This holds for every selector, environment and result token. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions ArithmeticRelativeHornCases
 ArithmeticLogicalDeductions ArithmeticBinaryConstructors ArithmeticQuantifierBlocks.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From ManuscriptArithmeticTerminal Require FreshTest Observability.
From ManuscriptArithmeticTransport Require BoundedObservation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Theorem no_tree G V R m H a E A B q d (M:derives G(ObservationProgram.model V R m H))
 (O:derives G(observes V H a E (binary TPi A B) q d)):derives G Bot.
Proof.
 eapply ObservationProgram.inversion;[exact M|exact O|].
 cbn [heads branches];repeat split;unfold branch.
 all:eapply ArithmeticTreeDeductions.unary_distinct;[|ObservationCases.read_field 2];discriminate.
Qed.
Theorem no_witness G K A B:derives G(Not(BoundedObservation.within K (binary TPi A B))).
Proof.
 apply imp_intro;eapply BoundedObservation.open_bounds;[apply here|]. intros J f W R V H mv room models.
 pose proof (and_right _ _ _ (and_right _ _ _ models)) as rows.
 pose proof (and_left _ _ _ rows) as m;pose proof (and_right _ _ _ rows) as seen.
 eapply ex_elim;[exact seen|].
 pose proof (renaming _ _ S m) as next;rewrite ArgumentSelection.model_rename in next.
 eapply no_tree;[apply under;exact next|].
 unfold FreshTest.accepts in seen.
 match goal with |- derives (?P::?C) _ => pose proof (and_right _ _ _ (here C P)) as O end.
 unfold shift_term in O;rewrite !ArithmeticBinaryConstructors.binary_rename in O;exact O.
Qed.
Print Assumptions no_witness.
