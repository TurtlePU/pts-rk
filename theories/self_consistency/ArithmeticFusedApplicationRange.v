(** Spend one genuine source step on the application argument and select
    the larger physical window. Return its actual insertion table and the
    two computed witnesses together. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
  ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticBinaryConstructors ArithmeticTypingOffsetSetup ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup
  ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticFusedEnvironmentWidth
  ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame
  ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedEntries ArithmeticFusedFutureGuardedResult
  ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyActions
  ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow ArithmeticFusedComputedPrefixReplay ArithmeticFusedSourceRange
  ArithmeticTypingRowDescent ArithmeticFusedFutureEntry ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedApplicationRange.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module F:=ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Module D:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Local Abbreviation rn:=rename_term.
Local Abbreviation price0 s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation result0:=ArithmeticFusedFutureGuardedResult.result.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation coords:=ArithmeticFusedFutureFamilyInstance.coordinates.
Local Abbreviation narrow:=ArithmeticFusedFutureWindow.narrow.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation slot:=ArithmeticNormalizedProgram.slot.
Local Abbreviation Typing:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation profile s v w:=(ArithmeticFusedFutureLiftedBudget.state (ArithmeticWorkerConstructionSetup.source (worker s))
  (physical s) w (passed v) (depth v) (arity v) (env v)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].

Definition capacity s:=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticTypingOffsetParameters.context_bound (target s))).
Definition box s Z:=Add Z (capacity s).
Definition family s v w Z:=ArithmeticFusedFutureFamilyInstance.family s (source_depth v) (target_depth v) w (remaining v) (box s Z).
Definition selected s v input t A I:=And (ArithmeticFusedFutureWindow.point s v input I)
  (result0 (local s (narrow v input I)) (worlds s (narrow v input I)) (price0 s) t A).
Definition answer s v input t A:=exists_block 1 (capacity s)
  (selected (move_setup Datatypes.S s) (move_frame Datatypes.S v) (up 1 input) (up 1 t) (up 1 A) (Var 0)).
Lemma capacity_ren s f:rn f (capacity s)=capacity (move_setup f s).
Proof. unfold capacity;rewrite <-target_ren;reflexivity. Qed.
Lemma family_ren s v w Z f:F.ren f (family s v w Z)=family (move_setup f s) (move_frame f v) (rn f w) (rn f Z).
Proof. unfold family;rewrite ArithmeticFusedFutureFamilyInstance.family_ren;unfold box;cbn [rename_term];rewrite capacity_ren;reflexivity. Qed.
Lemma window_ren s v w Z e f:F.ren f (S0.window (family s v w Z) e)=
  S0.window (family (move_setup f s) (move_frame f v) (rn f w) (rn f Z)) (rn f e).
Proof. exact (f_equal (fun Q=>S0.window Q (rn f e)) (family_ren s v w Z f)). Qed.

Definition select_window G s v w Z input t A
  (aligned:tick v=passed v) (bounds:forall i,i<15->derives G (Le (coords (physical s) v i) Z))
  (started:derives G (start s v)) (kept:derives G (stored_for true s v)) (live:derives G (profile s v w))
  (within:derives G (Le input (remaining v)))
  (ih:derives G (F.spec (S0.window (family s v w Z) input) (arity v) (domain v) t A))
  (nf:derives G (F.normal (family s v w Z) (arity v) t)) : derives G (answer s v input t A).
Proof.
  assert (span:derives G (Le (Add (passed v) input) (duration s))) by
    (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact within|field started]).
  pose (cap:=capacity s). pose (f:=Datatypes.S).
  pose proof (push 1 cap G _ ih) as hi;unfold raise in hi;rewrite ArithmeticFusedFutureFamilyActions.spec_ren,window_ren in hi.
  pose proof (push 1 cap G _ nf) as hn;unfold raise in hn;rewrite ArithmeticFusedFutureFamilyActions.normal_ren,family_ren in hn.
  pose proof (push 1 cap G _ live) as hl;unfold raise in hl;rewrite ArithmeticFusedFutureFamilyActions.profile_ren in hl.
  pose proof (push 1 cap G _ kept) as hk;unfold raise in hk;rewrite stored_ren_for in hk.
  unfold answer;eapply (ArithmeticBoundedBlockMapping.map_block 1 cap);
    [|exact (ArithmeticFusedFutureWindow.construct G s v input started span)].
  apply and_intro;[apply here|]. pose (s':=move_setup f s). pose (v':=move_frame f v).
  pose (next:=narrow v' (rn f input) (Var 0)).
  eapply (ArithmeticFusedFutureFamilyInstance.use_concrete _ s' next (rn f w) (box s' (rn f Z))).
  - change (rn f (tick v)=rn f (passed v));rewrite aligned;reflexivity.
  - intros i hi0. destruct (Nat.eq_dec i 15) as [->|other].
    + eapply transitive;[apply under,here|].
      match goal with |- derives ?J _ => change (derives J (Le (rn f (capacity s)) (box s' (rn f Z)))) end;rewrite capacity_ren;apply ArithmeticDigitBounds.extend_left.
    + assert (small:i<15) by lia. pose proof (push 1 cap G _ (bounds i small)) as h;unfold raise in h.
      match type of h with derives ?J _ => change (derives J (Le (rn (fun j=>1+j) (coords (physical s) v i)) (rn f Z))) in h end.
      rewrite ArithmeticFusedFutureFamilyContext.coordinates_ren in h.
      eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]. apply under.
      unfold next;destruct i as [|i];[exact h|];do 14 (destruct i as [|i];[exact h|]);lia.
  - apply under;exact hi.
  - eapply and_right;apply here.
  - apply under;exact hk.
  - apply under;exact hl.
  - eapply and_left;apply here.
  - apply under;exact hn.
Defined.

Definition argument G s v w Z M j T L e a t A
  (ih:derives G (S0.stage (family s v w Z) M (remaining v) j))
  (state:derives G (D.state (origin s) j T L))
  (bt:derives G (Le T (D.pool_limit (origin s)))) (bl:derives G (Le L (D.pool_limit (origin s))))
  (arg:derives G (fact L (D.carrier (origin s)) (slot Typing) [arity v;domain v;t;A]))
  (extent:derives G (Le a (Succ M))) (span:derives G (Le (S0.reserve e M (Succ j)) (remaining v)))
  (aligned:tick v=passed v) (bounds:forall i,i<15->derives G (Le (coords (physical s) v i) Z))
  (started:derives G (start s v)) (kept:derives G (stored_for true s v)) (live:derives G (profile s v w))
  (nf:derives G (F.normal (family s v w Z) (arity v) t)) : derives G (answer s v (Add a e) t A).
Proof.
  eapply select_window;[exact aligned|exact bounds|exact started|exact kept|exact live| | |exact nf].
  - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
    eapply transitive;[exact (S0.debit G e M j a extent)|exact span].
  - exact (S0.child G (family s v w Z) M (remaining v) j T L e a _ _ _ _ ih state bt bl arg extent span).
Defined.

(** Argument 1 is the actual argument of the original application rule.
    Its head and its hidden classifier premises share this same smaller table. *)
Definition literal_argument G R m L n x
  (h:derives G (ArithmeticRelativeHornActions.matrix ArithmeticNormalizedProgram.typing_application R m L n x)) :
  derives G (fact (up 15 L) (up 15 n) (slot Typing) [Var 0;Var 1;Var 3;Var 4]).
Proof. exact (ArithmeticRelativeHornArguments.recursive_premise _ ArithmeticNormalizedProgram.typing_application R m L n x 1
  (slot Typing) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl h). Defined.
Definition argument_normal G s v w Z f t (started:derives G (start s v))
  (parent:derives G (F.normal (family s v w Z) (arity v) (ArithmeticCheckerProgram.binary StructuralCodes.TApp f t))) :
  derives G (F.normal (family s v w Z) (arity v) t).
Proof.
  pose proof (ArithmeticTypingOffsetSetup.source_auxiliary G (independent s) (and_left _ _ _ (and_right _ _ _ started))) as model.
  eapply and_right; eapply (ArithmeticNormalViews.node_children _ ArithmeticBinaryConstructors.AppNode
    _ _ _ _ _ (arity v) f t);[exact model|].
  eapply (ArithmeticNormalAtomicView.normal_atomic _ StructuralCodes.TApp);[discriminate|exact model|exact parent].
Defined.

(** Fix both original observers before constructing the physical horizon.
    The first summand pays the existing source-family time-room requirement. *)
Definition initial_reach source captured e:=S0.reserve (Add (normal_bound captured) e)
  (normal_bound captured) (D.carrier source).
Definition initial_duration source captured e:=Add (B.source source) (initial_reach source captured e).
Definition root_window G s v captured e (root:passed v=Zero) (chosen:duration s=initial_duration (origin s) captured e)
  (started:derives G (start s v)) : derives G (And (ArithmeticFusedFutureWindow.result s v (initial_reach (origin s) captured e))
    (And (Le (Add (B.source (origin s)) (initial_reach (origin s) captured e)) (duration s))
         (Le (normal_bound captured) (Add (normal_bound captured) e)))).
Proof.
  apply and_intro;[eapply ArithmeticFusedFutureWindow.construct;[exact started|]|].
  - rewrite root,chosen;eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticDigitBounds.extend_left].
  - rewrite chosen;apply and_intro;[apply reflexive|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End ArithmeticFusedApplicationRange.
Print Assumptions ArithmeticFusedApplicationRange.argument.
Print Assumptions ArithmeticFusedApplicationRange.literal_argument.
Print Assumptions ArithmeticFusedApplicationRange.root_window.
