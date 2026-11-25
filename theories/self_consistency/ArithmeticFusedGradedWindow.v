(** The actual argument premise of the normalized application uses a wider
    insertion table chosen from the existing physical observer. The strict
    source-row hypothesis returns residual validity for both worker outputs. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticFusedApplicationRange ArithmeticFusedGradedSource
 ArithmeticFusedGradedFamily ArithmeticFusedGradedLookup ArithmeticFusedResidualResult.
Module ArithmeticFusedGradedWindow.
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
Module App:=ArithmeticFusedApplicationRange.ArithmeticFusedApplicationRange.
Module Gr:=ArithmeticFusedGradedFamily.ArithmeticFusedGradedFamily.
Module GS:=ArithmeticFusedGradedSource.ArithmeticFusedGradedSource.
Local Abbreviation family:=App.family.
Local Abbreviation capacity:=App.capacity.
Local Abbreviation box:=App.box.
Local Abbreviation result0:=ArithmeticFusedResidualResult.result.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation coords:=ArithmeticFusedFutureFamilyInstance.coordinates.
Local Abbreviation narrow:=ArithmeticFusedFutureWindow.narrow.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation slot:=ArithmeticNormalizedProgram.slot.
Local Abbreviation Typing:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation profile s v w:=(ArithmeticFusedFutureLiftedBudget.state (ArithmeticWorkerConstructionSetup.source (worker s))
  (physical s) w (passed v) (depth v) (arity v) (env v)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].

Definition selected s v input seed g t A I:=And (ArithmeticFusedFutureWindow.point s v input I)
 (result0 (local s (narrow v input I)) (worlds s (narrow v input I)) (price0 s) seed g t A).
Definition answer s v input seed g t A:=exists_block 1 (capacity s)
 (selected (move_setup Datatypes.S s) (move_frame Datatypes.S v) (up 1 input)
  (up 1 seed) (up 1 g) (up 1 t) (up 1 A) (Var 0)).
Definition select_window G s v w Z input seed g t A
  (aligned:tick v=passed v) (bounds:forall i,i<15->derives G (Le (coords (physical s) v i) Z))
  (started:derives G (start s v)) (kept:derives G (stored_for true s v)) (live:derives G (profile s v w))
  (within:derives G (Le input (remaining v)))
  (ih:derives G (Gr.spec (Gr.Family (S0.window (family s v w Z) input) seed g) (arity v) (domain v) t A))
  (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
  (nf:derives G (F.normal (family s v w Z) (arity v) t)) : derives G (answer s v input seed g t A).
Proof.
  assert (span:derives G (Le (Add (passed v) input) (duration s))) by
    (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact within|field started]).
  pose (cap:=capacity s). pose (f:=Datatypes.S).
  pose proof (push 1 cap G _ ih) as hi;unfold raise in hi;rewrite Gr.spec_ren in hi.
  change (Gr.ren (fun j=>1+j) (Gr.Family (S0.window (family s v w Z) input) seed g)) with
    (Gr.Family (F.ren f (S0.window (family s v w Z) input)) (rn f seed) (rn f g)) in hi.
  rewrite App.window_ren in hi.
  pose proof (push 1 cap G _ root) as hr;unfold raise in hr;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in hr.
  pose proof (push 1 cap G _ nf) as hn;unfold raise in hn;rewrite ArithmeticFusedFutureFamilyActions.normal_ren,App.family_ren in hn.
  pose proof (push 1 cap G _ live) as hl;unfold raise in hl;rewrite ArithmeticFusedFutureFamilyActions.profile_ren in hl.
  pose proof (push 1 cap G _ kept) as hk;unfold raise in hk;rewrite stored_ren_for in hk.
  unfold answer;eapply (ArithmeticBoundedBlockMapping.map_block 1 cap);
    [|exact (ArithmeticFusedFutureWindow.construct G s v input started span)].
  apply and_intro;[apply here|]. pose (s':=move_setup f s). pose (v':=move_frame f v).
  pose (next:=narrow v' (rn f input) (Var 0)).
  pose (fam:=ArithmeticFusedFutureFamilyInstance.family s' (source_depth next) (target_depth next)
    (rn f w) (remaining next) (box s' (rn f Z))).
  eapply (Gr.use _ (Gr.Family fam (rn f seed) (rn f g)) (coords (physical s') next) (arity next) (domain next)).
  - intros i hi0. destruct (Nat.eq_dec i 15) as [->|other].
    + eapply transitive;[apply under,here|].
      match goal with |- derives ?J _ => change (derives J (Le (rn f (capacity s)) (box s' (rn f Z)))) end;rewrite App.capacity_ren;apply ArithmeticDigitBounds.extend_left.
    + assert (small:i<15) by lia. pose proof (push 1 cap G _ (bounds i small)) as h;unfold raise in h.
      match type of h with derives ?J _ => change (derives J (Le (rn (fun j=>1+j) (coords (physical s) v i)) (rn f Z))) in h end.
      rewrite ArithmeticFusedFutureFamilyContext.coordinates_ren in h.
      eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]. apply under.
      unfold next;destruct i as [|i];[exact h|];do 14 (destruct i as [|i];[exact h|]);lia.
  - apply under;exact hi.
  - apply and_intro;[|apply under;exact hr].
    eapply ArithmeticFusedFutureFamilyInstance.collect_concrete.
    + change (rn f (tick v)=rn f (passed v));rewrite aligned;reflexivity.
    + eapply and_right;apply here.
    + apply under;exact hk.
    + apply under;exact hl.
    + eapply and_left;apply here.
  - apply under;exact hn.
Defined.
Section Application.
Variables (G:list formula) (original:setup) (k0 n0 available w Z:term) (a:nat->term).
Let s:=move_setup (fun i=>15+i) original.
Let v:=ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 available a (Var 0) (Var 1).
Variables (j M pool L x e p seed g:term).
Definition argument
 (matrix:derives G (ArithmeticRelativeHornActions.matrix ArithmeticNormalizedProgram.typing_application
   (syntax_table (origin original)) (Succ (syntax_bound (origin original))) L (D.carrier (origin original)) x))
 (ih:derives G (GS.rows false (family s v w Z) seed M available j))
 (rows:derives G (D.state (origin s) j pool (up 15 L)))
 (bt:derives G (Le pool (D.pool_limit (origin s)))) (bl:derives G (Le (up 15 L) (D.pool_limit (origin s))))
 (extent:derives G (Le p (Succ M))) (reach:derives G (Le (S0.reserve e M (Succ j)) available))
 (grade:derives G (Le (Add g (Succ j)) (D.carrier (origin s))))
 (bounds:forall i,i<15->derives G (Le (coords (physical s) v i) Z))
 (started:derives G (start s v)) (kept:derives G (stored_for true s v)) (live:derives G (profile s v w))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (normal:derives G (F.normal (family s v w Z) (arity v) (ArithmeticCheckerProgram.binary StructuralCodes.TApp (Var 2) (Var 3)))) :
 derives G (answer s v (Add p e) seed g (Var 3) (Var 4)).
Proof.
 eapply select_window;[reflexivity|exact bounds|exact started|exact kept|exact live| | |exact root|].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[exact (S0.debit G e M j p extent)|exact reach].
 - eapply (GS.child G (family s v w Z) seed M available j pool (up 15 L) e p g);
   [exact ih|exact rows|exact bt|exact bl|exact (App.literal_argument _ _ _ _ _ _ matrix)
   |exact extent|exact reach|exact (and_left _ _ _ (GS.child_grades G (family s v w Z) g j grade))].
 - exact (App.argument_normal _ s v w Z _ _ started normal).
Defined.
End Application.
End ArithmeticFusedGradedWindow.
Print Assumptions ArithmeticFusedGradedWindow.argument.
