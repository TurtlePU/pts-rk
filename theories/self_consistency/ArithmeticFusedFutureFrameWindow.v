(** Reserve the physical binder depth and the future-query range separately.
    Changing the latter constructs its insertion table; the original source
    observer, physical frame and stored environment remain the same. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureTypingDepth.
Module ArithmeticFusedFutureFrameWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition window v e I:=ArithmeticFusedFutureFrameEntries.Frame
 (ArithmeticFusedFutureFrameEntries.tick v) (ArithmeticFusedFutureFrameEntries.cost v)
 (ArithmeticFusedFutureFrameEntries.clock v) (ArithmeticFusedFutureFrameEntries.source_depth v)
 (ArithmeticFusedFutureFrameEntries.target_depth v) (ArithmeticFusedFutureFrameEntries.passed v)
 (ArithmeticFusedFutureFrameEntries.arity v) (ArithmeticFusedFutureFrameEntries.domain v)
 (ArithmeticFusedFutureFrameEntries.depth v) (ArithmeticFusedFutureFrameEntries.context v)
 (ArithmeticFusedFutureFrameEntries.env v) e I (ArithmeticFusedFutureFrameEntries.storage v).
Lemma window_ren v e I f:ArithmeticFusedFutureFrameEntries.move_frame f (window v e I)=
 window (ArithmeticFusedFutureFrameEntries.move_frame f v) (rn f e) (rn f I).
Proof. reflexivity. Qed.
Definition start G s v e I
 (old:derives G (ArithmeticFusedFutureFrameEntries.start s v))
 (space:derives G (Le (Add (ArithmeticFusedFutureFrameEntries.passed v) e) (ArithmeticFusedFutureFrameEntries.duration s))):
 derives G (ArithmeticFusedFutureFrameEntries.start s (window v e I)).
Proof. unfold ArithmeticFusedFutureFrameEntries.start in *;
 repeat first [field old|exact space|apply and_intro]. Defined.
Definition stored_for retained G s v e I (old:derives G (ArithmeticFusedFutureFrameEntries.stored_for retained s v)):
 derives G (ArithmeticFusedFutureFrameEntries.stored_for retained s (window v e I)).
Proof. exact old. Defined.
Definition stored := stored_for false.
Definition aligned G v e I (old:derives G (ArithmeticFusedFutureTypingDepth.aligned v)):
 derives G (ArithmeticFusedFutureTypingDepth.aligned (window v e I)).
Proof. exact old. Defined.
Definition source_space G s v e
 (depth:derives G (Le (ArithmeticFusedFutureFrameEntries.passed v)
  (ArithmeticFusedFutureBinderChoice.source (ArithmeticFusedFutureFrameEntries.origin s))))
 (reserve:derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source (ArithmeticFusedFutureFrameEntries.origin s)) e)
  (ArithmeticFusedFutureFrameEntries.duration s))):
 derives G (Le (Add (ArithmeticFusedFutureFrameEntries.passed v) e) (ArithmeticFusedFutureFrameEntries.duration s)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact depth|apply reflexive]|exact reserve]. Defined.
Definition construct G s v e X
 (old:derives G (ArithmeticFusedFutureFrameEntries.start s v))
 (space:derives G (Le (Add (ArithmeticFusedFutureFrameEntries.passed v) e) (ArithmeticFusedFutureFrameEntries.duration s)))
 (then_:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall I,
  derives J (ArithmeticFusedFutureFrameEntries.start (ArithmeticFusedFutureFrameEntries.move_setup f s)
   (window (ArithmeticFusedFutureFrameEntries.move_frame f v) (rn f e) I))->
  derives J (ArithmeticTypingOffsetSetup.conditions
   (ArithmeticTypingOffsetReamount.at_amount (ArithmeticFusedFutureFrameEntries.target (ArithmeticFusedFutureFrameEntries.move_setup f s)) (rn f e) I))->
  derives J (rename_formula f X)):derives G X.
Proof.
 assert (hp:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedFutureFrameEntries.target s))) by
  (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ old))))).
 assert (fit:derives G (Le e (ArithmeticTypingOffsetParameters.amount (ArithmeticFusedFutureFrameEntries.target s)))).
 { change (derives G (Le e (ArithmeticFusedFutureFrameEntries.duration s))).
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact space]. }
 pose proof (renaming _ _ Datatypes.S old) as hh;rewrite ArithmeticFusedFutureFrameEntries.start_ren in hh.
 pose proof (renaming _ _ Datatypes.S space) as ss.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct _ _ e hp fit)|].
 eapply (then_ _ Datatypes.S);[intros A HA;apply under,renaming;exact HA|eapply start;[apply under;exact hh|apply under;exact ss]|].
 rewrite <-ArithmeticFusedFutureFrameEntries.target_ren.
 eapply and_right;apply here.
Defined.
End ArithmeticFusedFutureFrameWindow.
Print Assumptions ArithmeticFusedFutureFrameWindow.construct.
