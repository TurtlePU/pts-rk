(** Fixed tables for the endpoints of every equality in a source proof.
    The six-rule width pays for total erasure of a translated scoped term.
    The larger original width pays for the scopes of its Church fields. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceCoherence Require Untagged UntaggedRows UntaggedView SubstituteState.
From ManuscriptUntaggedEquality Require Midpoint StagePrices StageModels StageAllocation SourceRoom ProductSites.
From ManuscriptUntaggedEquality Require Import Sites.
From ManuscriptUntaggedErasure Require Window.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticDomainSyntax
 ArithmeticOrderDeductions ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition raw Q := it 1024 Q.
Definition six Q := it 768 Q.
Definition bound Q := it 1032 Q.
Definition cap V := ArithmeticFiniteSetActions.capacity (Succ V).

Lemma fee G Q : derives G (Le (Midpoint.fee Q) (six Q)).
Proof.
 pose (f := fun _ : nat => Q).
 pose proof (ArithmeticTermTowerBounds.expression_bound (Midpoint.fee (Var 0)) G f Q (fun _ => reflexive G Q)) as bill.
 unfold Midpoint.fee in bill; rewrite Window.width_sub,UntaggedRows.width_sub in bill.
 eapply transitive; [exact bill|apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
Qed.
Lemma size G Q t (fits : derives G (Le t (raw Q))) : derives G (Le (cap t) (bound Q)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (cap (Var 0)) G (fun _ => t) (raw Q) (fun _ => fits)) as price.
 exact (transitive _ _ _ _ price (StagePrices.advance G 1024 1032 (ArithmeticTermTowerBounds.height(cap(Var 0))) Q ltac:(vm_compute;lia))).
Qed.
Lemma tag_size G Q : derives G (Le (UntaggedRows.width Q) (raw Q)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (UntaggedRows.width (Var 0)) G (fun _=>Q) Q (fun _=>reflexive G Q)) as bill.
 rewrite UntaggedRows.width_sub in bill; eapply transitive; [exact bill|apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
Qed.
Definition sites Q Tag R H := Midpoint.sites Q Tag (raw Q) R (six Q) H.
Lemma built G Q Tag R H (T : derives G (Untagged.table (UntaggedRows.width Q) Tag))
 (F : StageAllocation.group G Q 1024 R 1 (fun _=>768) H) :
 derives G (ProductSites.ready (sites Q Tag R (H 0))).
Proof.
 apply and_intro; [apply and_intro;[exact T|apply and_intro]|apply and_intro].
 - exact (StageModels.raw_model _ _ _ _ _ _ F).
 - exact (snd (StageModels.members _ _ _ _ _ _ F 0 ltac:(lia))).
 - exact (StagePrices.advance G 768 1024 256 Q ltac:(vm_compute;lia)).
 - exact (transitive _ _ _ _ (SourceRoom.scope_digits G Q)
     (ArithmeticTermTowerBounds.height_monotone 21 1024 ltac:(lia) G Q)).
Qed.

Theorem allocate G Q Z
 (use : forall J f Tag R H, mv G J f ->
   derives J (ProductSites.ready (sites (rn f Q) Tag R H)) ->
   derives J (Le Tag (bound (rn f Q))) -> derives J (Le R (bound (rn f Q))) ->
   derives J (Le H (bound (rn f Q))) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact (Untagged.build G (UntaggedRows.width Q))|].
 match goal with |-derives (?A::?C) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose proof (and_left _ _ _ (here C A)) as cap0;pose proof (and_right _ _ _ (here C A)) as tag end.
 unfold shift_term in tag.
 rewrite SubstituteState.width_ren in tag.
 eapply (StageAllocation.open_at _ (rn S Q) 1024 1 (fun _=>768)); intros J f u R H F.
 unfold shift_formula; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (u _ tag) as T; rewrite UntaggedView.table_ren, SubstituteState.width_ren in T.
 pose proof (u _ cap0) as cap1.
 change (derives J (Le (rn f (Var 0)) (cap (rn f (rn S (UntaggedRows.width Q)))))) in cap1.
 rewrite !SubstituteState.width_ren in cap1.
 apply (use J _ (rn f (Var 0)) R (H 0) (Supply.join _ _ _ _ _ m u)); rewrite <- (rename_term_comp Q f S).
 - exact (built J _ _ _ _ T F).
 - exact (transitive _ _ _ _ cap1 (size J _ _ (tag_size J _))).
 - exact (transitive _ _ _ _ (StageModels.raw_bound _ _ _ _ _ _ F) (size J _ _ (reflexive _ _))).
 - eapply transitive; [exact (fst (StageModels.members _ _ _ _ _ _ F 0 ltac:(lia)))|].
   apply size. exact (ArithmeticTermTowerBounds.height_monotone 768 1024 ltac:(lia) J _).
Qed.
Print Assumptions allocate.
