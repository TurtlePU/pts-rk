(** Realize original product congruence inside a source slot. The two
    recursive packets may name different raw and six-rule checkers. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family StagePacket.
From ManuscriptUntaggedEquality Require ProductFamilies ProductSites ProductShell StagePrices StageShare StageAllocation Congruence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi := (binary TPi).
Local Abbreviation mapped f := (RoundLogic.mapped (rn f)).

Lemma state_ren e a n x y f : rename_formula f (StagePacket.state e a n x y) =
 StagePacket.state (act f e) (act f a) (rn f n) (rn f x) (rn f y).
Proof. unfold StagePacket.state; cbn [rename_formula]; rewrite model_rename, TypingViews.model_ren, family_ren; reflexivity. Qed.

Lemma own G e V H cap n x y (F : derives G (family e V H cap n x y)) :
 derives G (family e V H V n x y).
Proof.
 apply Family.introduce; intros J f v a w b m L R.
 pose proof (m _ F) as P; rewrite family_ren in P.
 eapply Sites.take; [exact (Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ P L R)|].
 intros I g d u _ row; rewrite answer_ren.
 eapply Sites.put; [exact (Payment.within _ _ _ _ _ 1 row)|exact row].
Qed.

Lemma store G e z R H P K n x y cap
 (p := StageAllocation.params z R H P K)
 (F : ProductShell.supply G p) (r : derives G (Le P (it StagePrices.storage z)))
 (s : derives G (Le (K 3) (it StagePrices.storage z)))
 (result : derives G (family e (p 15) (p 16) cap n x y)) :
 derives G (StagePacket.packet e (it StagePrices.storage z) n x y).
Proof.
 pose (a := fun i => nth i [p 7;P;p 15;K 3] Zero).
 apply (StagePacket.put G e a).
 - intros [|[|[|[|j]]]] hj; cbn [a nth]; first [exact r|exact s|lia|
   exact (ArithmeticTermTowerBounds.height_monotone StagePrices.raw StagePrices.storage ltac:(vm_compute;lia) G z)|
   exact (ArithmeticTermTowerBounds.height_monotone StagePrices.result StagePrices.storage ltac:(vm_compute;lia) G z)].
 - apply and_intro; [exact (ProductShell.receiving_raw _ _ F)|].
   apply and_intro; [exact (ProductShell.result_model _ _ F)|exact (own _ _ _ _ _ _ _ _ result)].
Qed.

Lemma from_states G e a b z n x y x' y'
 (F : derives G (ProductSites.ready e))
 (width : derives G (Le (e 2) z))
 (rw : derives G (Le (a 0) z)) (sw : derives G (Le (a 2) z))
 (rw' : derives G (Le (b 0) z)) (sw' : derives G (Le (b 2) z))
 (dom : derives G (StagePacket.state e a n x x'))
 (cod : derives G (StagePacket.state e b (Succ n) y y')) :
 derives G (StagePacket.packet e (it StagePrices.storage z) n (pi x y) (pi x' y')).
Proof.
 eapply (StageAllocation.allocate G z); intros J f m R H P K supply paid cost.
 rewrite packet_ren, ArithmeticTermTowerBounds.iterate_rename, !ArithmeticBinaryConstructors.binary_rename.
 pose (p := StageAllocation.params (rn f z) R H P K).
 pose (sm := ProductShell.raw_model J p supply). pose (six := ProductShell.old_model J p supply).
 pose (grow := ArithmeticTermTowerBounds.increasing 512 J (rn f z)).
 pose proof (m _ dom) as D; pose proof (m _ cod) as C; rewrite state_ren in D,C.
 pose proof (m _ F) as ready; rewrite ProductSites.ready_ren in ready.
 pose (l := StageShare.share _ _ _ _ _ _ _ _ _ _ sm six
   (transitive _ _ _ _ (m _ rw) grow) (m _ sw) D).
 pose (r := StageShare.share _ _ _ _ _ _ _ _ _ _ sm six
   (transitive _ _ _ _ (m _ rw') grow) (m _ sw') C).
 exact (store J (act f e) (rn f z) R H P K (rn f n) _ _ _ supply paid cost
   (ProductFamilies.products J _ p _ _ _ _ _ _ _ ready supply (transitive _ _ _ _ (m _ width) grow) l r)).
Qed.

Theorem product G e z n x y x' y'
 (F : derives G (ProductSites.ready e)) (width : derives G (Le (e 2) z))
 (dom : derives G (StagePacket.packet e z n x x'))
 (cod : derives G (StagePacket.packet e z (Succ n) y y')) :
 derives G (StagePacket.packet e (it StagePrices.storage z) n (pi x y) (pi x' y')).
Proof.
 eapply StagePacket.take; [exact dom|]; intros I f m a fits D.
 pose proof (m _ cod) as C; rewrite packet_ren in C.
 eapply StagePacket.take; [exact C|]; intros J g u b fits' B.
 rewrite !packet_ren, !ArithmeticTermTowerBounds.iterate_rename, !ArithmeticBinaryConstructors.binary_rename.
 pose proof (u _ (m _ F)) as ready; rewrite !ProductSites.ready_ren in ready.
 pose proof (u _ D) as A; rewrite state_ren in A.
 exact (from_states _ _ _ _ _ _ _ _ _ _ ready (u _ (m _ width))
   (u _ (fits 0 ltac:(lia))) (u _ (fits 2 ltac:(lia))) (fits' 0 ltac:(lia)) (fits' 2 ltac:(lia)) A B).
Qed.
Print Assumptions product.
