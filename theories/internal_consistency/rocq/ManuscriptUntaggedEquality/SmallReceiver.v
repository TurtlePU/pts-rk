(** The non-product congruences need one original service and two six-rule
    tables. Each child can be read independently of its earlier table codes. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require StagePacket StageShare StageModels StagePrices StageAllocation ProductStep.
From ManuscriptSourceSix Require ChurchCongruence SignedApplication.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition raw z := it 512 z.
Definition width z := it StagePrices.abstraction z.
Definition budget z := it StagePrices.storage z.
Definition group G z R H := StageAllocation.group G z 512 R 2 StageAllocation.before H.
Definition little G z R H (F : group G z R H) : derives G (TypingProgram.model z R (Succ (raw z)) (H 0)) := snd (StageModels.members _ _ _ _ _ _ F 0 ltac:(lia)).
Definition big G z R H (F : group G z R H) : derives G (TypingProgram.model (width z) R (Succ (raw z)) (H 1)) := snd (StageModels.members _ _ _ _ _ _ F 1 ltac:(lia)).
Definition original G z R H (F : group G z R H) := StageModels.raw_model _ _ _ _ _ _ F.
Lemma borrow G e z R H n x y (F : group G z R H) (child : derives G (StagePacket.packet e z n x y)) :
 derives G (family e z (H 0) z n x y).
Proof.
 eapply StagePacket.take; [exact child|]. intros J f m a fits state; rewrite family_ren.
 pose proof (m _ (little _ _ _ _ F)) as six; rewrite TypingViews.model_ren in six.
 pose proof (m _ (original _ _ _ _ F)) as dst; rewrite model_rename in dst.
 pose proof (m _ (ArithmeticTermTowerBounds.increasing 512 G z)) as cover.
 exact (StageShare.share _ _ _ _ _ _ _ _ _ _ dst six
   (transitive _ _ _ _ (fits 0 ltac:(lia)) cover) (fits 2 ltac:(lia)) state).
Qed.
Lemma retain G e z R H n x y (F : group G z R H)
 (child : derives G (family e z (H 0) z n x y)) :
 derives G (family e (width z) (H 1) z n x y).
Proof.
 apply Family.introduce; intros J f v a w b m L U.
 pose proof (m _ (little _ _ _ _ F)) as src; pose proof (m _ (big _ _ _ _ F)) as dst;
 rewrite TypingViews.model_ren in src,dst.
 pose proof (m _ child) as D; rewrite family_ren in D.
 exact (ChurchCongruence.copy J (rn f z) (rn f (H 0)) (rn f R) (Succ (rn f (raw z)))
   (rn f (width z)) (rn f (H 1)) (rn f n) (rn f z) a b src dst
   (m _ (ArithmeticTermTowerBounds.increasing StagePrices.abstraction G z))
   (Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ D L U)).
Qed.

Theorem run G e z n x y
 (step : forall J f R H, mv G J f -> group J (rn f z) R H ->
   derives J (family (act f e) (width (rn f z)) (H 1) (width (rn f z))
      (rn f n) (rn f x) (rn f y))) :
 derives G (StagePacket.packet e (budget z) n x y).
Proof.
 eapply (StageAllocation.open_at G z 512 2 StageAllocation.before); intros J f m R H F.
 rewrite StagePacket.packet_ren. unfold budget; rewrite ArithmeticTermTowerBounds.iterate_rename.
 pose (v := rn f z). pose (a := fun i => nth i [raw v;R;width v;H 1] Zero).
 pose (limit := StagePrices.table_fits J v).
 assert (rw : derives J (Le (raw v) (it StagePrices.result v))) by
   exact (ArithmeticTermTowerBounds.height_monotone 512 StagePrices.result ltac:(vm_compute;lia) J v).
 assert (sw : derives J (Le (width v) (it StagePrices.result v))) by
   exact (ArithmeticTermTowerBounds.height_monotone StagePrices.abstraction StagePrices.result ltac:(vm_compute;lia) J v).
 pose (hi := ArithmeticTermTowerBounds.height_monotone StagePrices.result StagePrices.storage ltac:(vm_compute;lia) J v).
 apply (StagePacket.put J _ a).
 - intros [|[|[|[|i]]]] ok; cbn [a nth]; try lia.
   + exact (transitive _ _ _ _ rw hi).
   + exact (transitive _ _ _ _ (StageModels.raw_bound _ _ _ _ _ _ F) (limit _ rw)).
   + exact (transitive _ _ _ _ sw hi).
   + exact (transitive _ _ _ _ (fst (StageModels.members _ _ _ _ _ _ F 1 ltac:(lia))) (limit _ sw)).
 - exact (and_intro _ _ _ (original _ _ _ _ F) (and_intro _ _ _ (big _ _ _ _ F) (step J f R H m F))).
Qed.
Print Assumptions run.
