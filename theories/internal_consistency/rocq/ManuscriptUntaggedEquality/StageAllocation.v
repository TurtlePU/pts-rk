(** Allocate the two groups used by original product congruence. Tables
    for the domain and codomain children can share the first six-rule
    checker. Only the last original and six-rule tables escape this step. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require StageModels StagePrices ProductShell.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Definition before i := match i with 0 => 0 | _ => StagePrices.abstraction end.
Definition after i := match i with 0 => StagePrices.shifted | 1 => StagePrices.prefix
 | 2 => StagePrices.body | _ => StagePrices.result end.
Definition widths z (levels : nat -> nat) i := it (levels i) z.
Definition group G z r R count levels H :=
 StageModels.group G (it r z) R count (widths z levels) H.
Lemma normalize G z f r R count levels H
 (old : StageModels.group G (rn f (it r z)) R count
   (RoundLogic.mapped (rn f) (widths z levels)) H) :
 group G (rn f z) r R count levels H.
Proof.
 rewrite ArithmeticTermTowerBounds.iterate_rename in old.
 destruct old as [cap raw member]. constructor; [exact cap|exact raw|].
 intros i hi. destruct (member i hi) as [small six].
 unfold RoundLogic.mapped, widths in small, six. rewrite ArithmeticTermTowerBounds.iterate_rename in small, six.
 split; assumption.
Qed.

Lemma open_at G z r n levels Z
 (use : forall J f, mv G J f -> forall R H,
   group J (rn f z) r R n levels H -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply (StageModels.open_group G (it r z) n (widths z levels)).
 intros J f m R H rows. apply (use J f m R H). apply normalize, rows.
Qed.

Definition params z R H P K i := nth i
 [z;H 0;it 512 z;R;it StagePrices.abstraction z;H 1;it StagePrices.abstraction z;
  it StagePrices.raw z;P;it StagePrices.shifted z;K 0;it StagePrices.prefix z;K 1;
  it StagePrices.body z;K 2;it StagePrices.result z;K 3] Zero.
Lemma supplied G z R H P K
 (old : group G z 512 R 2 before H)
 (new : group G z StagePrices.raw P 4 after K) : ProductShell.supply G (params z R H P K).
Proof.
 destruct old as [old_bound old_raw old_six]. destruct new as [new_bound new_raw new_six].
 constructor.
 - exact old_raw.
 - exact new_raw.
 - exact (snd (old_six 0 ltac:(lia))).
 - exact (snd (old_six 1 ltac:(lia))).
 - exact (snd (new_six 0 ltac:(lia))).
 - exact (snd (new_six 1 ltac:(lia))).
 - exact (snd (new_six 2 ltac:(lia))).
 - exact (snd (new_six 3 ltac:(lia))).
 - exact (ArithmeticTermTowerBounds.increasing StagePrices.abstraction G z).
 - exact (StagePrices.local_price G false StagePrices.binder z).
 - exact (StagePrices.local_price G true StagePrices.binder z).
 - apply reflexive.
 - exact (ArithmeticTermTowerBounds.height_monotone 512 StagePrices.abstraction ltac:(vm_compute;lia) G z).
 - eapply transitive; [exact (StagePrices.shifted_fits G z)|exact (ArithmeticTermTowerBounds.height_monotone
      StagePrices.shifted StagePrices.raw ltac:(vm_compute;lia) G z)].
 - exact (StagePrices.shifted_fits G z).
 - exact (ArithmeticTermTowerBounds.height_monotone 512 StagePrices.raw ltac:(vm_compute;lia) G z).
 - exact (StagePrices.paid G false StagePrices.church_prefix StagePrices.shifted StagePrices.raw z ltac:(vm_compute;lia)).
 - exact (StagePrices.paid G true StagePrices.church_prefix StagePrices.shifted StagePrices.prefix z ltac:(vm_compute;lia)).
 - exact (StagePrices.paid G false StagePrices.variable StagePrices.prefix StagePrices.raw z ltac:(vm_compute;lia)).
 - exact (StagePrices.paid G true StagePrices.variable StagePrices.prefix StagePrices.body z ltac:(vm_compute;lia)).
 - exact (StagePrices.paid G false StagePrices.binder StagePrices.body StagePrices.raw z ltac:(vm_compute;lia)).
 - exact (StagePrices.paid G true StagePrices.binder StagePrices.body StagePrices.result z ltac:(vm_compute;lia)).
Qed.

Theorem allocate G z Z
 (use : forall J f, mv G J f -> forall R H P K,
   ProductShell.supply J (params (rn f z) R H P K) ->
   derives J (Le P (it StagePrices.storage (rn f z))) ->
   derives J (Le (K 3) (it StagePrices.storage (rn f z))) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 eapply (open_at G z 512 2 before); intros I f m R H old.
 eapply (open_at I (rn f z) StagePrices.raw 4 after); intros J g u P K new.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (old' := normalize J (rn f z) g 512 (rn g R) 2 before (RoundLogic.mapped (rn g) H)
    (StageModels.move_group _ _ _ _ _ _ _ _ u old)).
 apply (use J _ (Supply.join _ _ _ _ _ m u) (rn g R) (RoundLogic.mapped (rn g) H) P K);
 rewrite <- (rename_term_comp z g f).
 - apply supplied; assumption.
 - eapply transitive; [exact (StageModels.raw_bound _ _ _ _ _ _ new)|].
   apply StagePrices.table_fits. exact (ArithmeticTermTowerBounds.height_monotone StagePrices.raw
     StagePrices.result ltac:(vm_compute;lia) J (rn g (rn f z))).
 - eapply transitive; [exact (fst (StageModels.members _ _ _ _ _ _ new 3 ltac:(lia)))|].
   apply StagePrices.table_fits, reflexive.
Qed.
Print Assumptions allocate.
