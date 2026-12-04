(** The two original checkers in this packet refer to the same accepted
    binary. One comes from the trace, the other has the width of the digit
    where source formation finishes. Both use the original sixteen rules. *)
From Stdlib Require Import List Lia.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require PriorOccurrence SourceBase SourceSeed StagePrices.
From ManuscriptPassSize Require RankWindow SourceSlots.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax
 ArithmeticModelCarrier ArithmeticCheckerArithmetization ArithmeticDoubleTowerDomain ArithmeticFiniteSetActions
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits
 ArithmeticSourceModelWitnesses ArithmeticEquality ArithmeticTowerRowSyntax ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation cap W := (ArithmeticFiniteSetActions.capacity (Succ W)).
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Definition initial (a : nat -> term) i := match i with 0 => a 20 | 1 => a 21 | _ => a i end.
Definition entry (a : nat -> term) := And (PriorOccurrence.frame (initial a))
 (And (Resources.data a) (And (digit (a 14) (a 13) (Formation.stop a) (a 0))
 (And (ArithmeticTypedSourceTreeViews.root_point (a 0) (a 1) (a 7) (a 8) (a 9) (a 10))
 (And (Depth.tree (a 18) (a 19) (a 8) (a 8))
      (And (Le (a 1) (a 17)) (And (Le (a 19) (a 17)) (Le (Workspace.price (a 0)) (a 18)))))))).

Lemma entry_ren a f : rename_formula f (entry a) = entry (act f a).
Proof.
 unfold entry, Depth.tree; cbn [rename_formula].
 rewrite PriorOccurrence.frame_ren,Resources.data_ren,ArithmeticBoundedDigitSubstitution.bounded_digit_rename,
   Formation.stop_ren,ArithmeticTypedSourceTreeViews.root_point_rename,DepthView.row_ren.
 unfold Workspace.price; rewrite ArithmeticTermTowerBounds.iterate_rename; reflexivity.
Qed.

Local Lemma storage G W q (within : derives G (Le W (Workspace.price q))) :
 derives G (Le (cap W) (SourceBase.raw q)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (cap (Var 0)) G (fun _ => W)
   (Workspace.price q) (fun _ => within)) as cost.
 eapply transitive; [exact cost|]. apply StagePrices.advance; vm_compute; lia.
Qed.

(** Both comparison receivers are allocated before the first source slot. *)
Definition comparison_room (a : nat -> term) :=
 And (Le (ArithmeticTermTowerBounds.iterate 768 (a 0)) (a 3))
     (Le (ArithmeticTermTowerBounds.iterate 768 (a 0)) (a 5)).
Lemma comparison_room_ren a f : rename_formula f (comparison_room a) = comparison_room (act f a).
Proof. unfold comparison_room; cbn [rename_formula]; rewrite ArithmeticTermTowerBounds.iterate_rename; reflexivity. Qed.

Local Lemma at_tables G e q R H Z (F : derives G (PriorOccurrence.frame e))
 (paid : derives G (digit (e 14) (e 13) (Formation.stop e) q))
 (built : derives G (Formation.rows e q R H))
 (use : forall J f a, mv G J f -> a 20 = rn f (e 0) -> a 7 = rn f (e 7) ->
    derives J (comparison_room a) -> derives J (entry a) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 pose (root := and_left _ _ _ (and_right _ _ _ F)).
 pose (binary := ArithmeticModelCarrier.original_fact G (e 0) q (e 1) R Binary
    [e 8;e 7;e 10] (Formation.original_width _ _ _ F paid) (and_left _ _ _ F)
    (and_left _ _ _ built) (and_left _ _ _ root)).
 pose (b := and_right _ _ _ (and_right _ _ _ built)).
 pose (rc := transitive _ _ _ _ (and_left _ _ _ b)
   (storage G q q (ArithmeticTermTowerBounds.increasing 256 G q))).
 pose (b' := and_right _ _ _ b).
 pose (hc := transitive _ _ _ _ (and_left _ _ _ b') (storage G _ q (reflexive _ _))).
 pose (checked := and_right _ _ _ b').
 pose proof (and_intro _ _ _ binary (and_left _ _ _ checked)) as point.
 eapply (Formation.prepare G e q R H _ F paid built); intros J f Tag S K z m ready.
 pose (a := SourceSeed.params (act f (Formation.checker e q R H)) Tag S K z).
 apply (use J f a m eq_refl eq_refl).
 { apply and_intro; [apply ArithmeticTermTowerBounds.height_monotone; lia|apply reflexive]. }
 pose proof (m _ F) as frame; rewrite PriorOccurrence.frame_ren in frame.
 pose proof (m _ paid) as mark; rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,Formation.stop_ren in mark.
 change (derives G (ArithmeticTypedSourceTreeViews.root_point q R (e 7) (e 8) (e 9) (e 10))) in point.
 pose proof (m _ point) as copy; rewrite ArithmeticTypedSourceTreeViews.root_point_rename in copy.
 pose proof (m _ (and_right _ _ _ checked)) as depth; unfold Depth.tree in depth; rewrite DepthView.row_ren in depth.
 pose (fixed := Resources.fixed _ a ready).
 pose (room := and_right _ _ _ (and_right _ _ _ fixed)).
 pose (width := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ room))).
 pose proof (m _ rc) as raw_code; cbn [rename_formula] in raw_code; unfold SourceBase.raw in raw_code; rewrite ArithmeticTermTowerBounds.iterate_rename in raw_code.
 pose proof (m _ hc) as depth_code; cbn [rename_formula] in depth_code; unfold SourceBase.raw in depth_code; rewrite ArithmeticTermTowerBounds.iterate_rename in depth_code.
 unfold entry; apply and_intro; [exact frame|]. apply and_intro; [exact ready|].
 apply and_intro; [exact mark|]. apply and_intro; [exact copy|]. apply and_intro; [exact depth|].
 apply and_intro; [exact (transitive _ _ _ _ raw_code width)|].
 apply and_intro; [exact (transitive _ _ _ _ depth_code width)|].
 change (derives J (Le (Workspace.price (rn f q)) (rn f (Workspace.price q)))).
 unfold Workspace.price; rewrite ArithmeticTermTowerBounds.iterate_rename; apply reflexive.
Qed.

Definition consumer G (e : nat -> term) Z := forall J f a, mv G J f ->
 a 20 = rn f (e 0) -> a 7 = rn f (e 7) -> derives J (entry a) -> derives J (rename_formula f Z).

Definition funded_consumer G (e : nat -> term) Z := forall J f a, mv G J f ->
 a 20 = rn f (e 0) -> a 7 = rn f (e 7) -> derives J (comparison_room a) ->
 derives J (entry a) -> derives J (rename_formula f Z).

Theorem at_paid_funded G e q Z (F : derives G (PriorOccurrence.frame e))
 (paid : derives G (digit (e 14) (e 13) (Formation.stop e) q)) (use : funded_consumer G e Z) : derives G Z.
Proof.
 eapply (Formation.receive G e q _ F paid); intros J f R H m built.
 pose proof (m _ F) as frame; rewrite PriorOccurrence.frame_ren in frame.
 pose proof (m _ paid) as mark; rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,Formation.stop_ren in mark.
 eapply (at_tables J (act f e) (rn f q) R H _ frame mark built).
 intros I g a u w p price ready; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use I (fun i => g (f i)) a (Supply.join _ _ _ _ _ m u)); [| |exact price|exact ready];
   unfold act in w,p; rewrite ArithmeticEquality.rename_term_comp in w,p; assumption.
Qed.

Theorem from_frame_funded G e Z (F : derives G (PriorOccurrence.frame e)) (use : funded_consumer G e Z) : derives G Z.
Proof.
 pose (segment := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 assert (room : derives G (Le (Formation.stop e) (e 11))).
 { eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
   exact (PriorOccurrence.inside _ _ Zero F (zero _ _)). }
 eapply (ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ segment room).
 intros J f q m _ paid. rewrite Formation.stop_ren in paid.
 pose proof (m _ F) as frame; rewrite PriorOccurrence.frame_ren in frame.
 eapply (at_paid_funded J (act f e) q _ frame paid).
 intros I g a u w p price ready; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use I (fun i => g (f i)) a (Supply.join _ _ _ _ _ m u)); [| |exact price|exact ready];
   unfold act in w,p; rewrite ArithmeticEquality.rename_term_comp in w,p; assumption.
Qed.

Theorem from_matrix_funded G Z (cut : derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accepted : derives G (embed ArithmeticCheckerArithmetization.A))
 (use : forall J f a, mv G J f -> a 20 = rn f (Var 0) -> a 7 = rn f (Var 1) ->
   derives J (comparison_room a) -> derives J (entry a) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply RankWindow.from_matrix; [exact cut|exact accepted|].
 intros J f m R c t l h M b T i v F.
 pose (e := fun k => nth k [rn f (Var 0);R;Zero;Zero;Zero;Zero;Zero;rn f (Var 1);c;t;l;h;M;b;T;i;v] Zero).
 eapply (from_frame_funded J e _ F).
 intros I g a u w p price ready; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use I (fun i => g (f i)) a (Supply.join _ _ _ _ _ m u)); [exact w|exact p|exact price|exact ready].
Qed.
Theorem at_paid G e q Z (F : derives G (PriorOccurrence.frame e))
 (paid : derives G (digit (e 14) (e 13) (Formation.stop e) q)) (use : consumer G e Z) : derives G Z.
Proof. eapply at_paid_funded; [exact F|exact paid|]. intros J f a m w p _; exact (use J f a m w p). Qed.

Theorem from_frame G e Z (F : derives G (PriorOccurrence.frame e)) (use : consumer G e Z) : derives G Z.
Proof. eapply from_frame_funded; [exact F|]. intros J f a m w p _; exact (use J f a m w p). Qed.

Theorem from_matrix G Z (cut : derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accepted : derives G (embed ArithmeticCheckerArithmetization.A))
 (use : forall J f a, mv G J f -> a 20 = rn f (Var 0) -> a 7 = rn f (Var 1) ->
   derives J (entry a) -> derives J (rename_formula f Z)) : derives G Z.
Proof. eapply from_matrix_funded; [exact cut|exact accepted|]. intros J f a m w p _; exact (use J f a m w p). Qed.

Print Assumptions from_matrix_funded.
Print Assumptions at_paid.
Print Assumptions from_frame.
Print Assumptions from_matrix.
