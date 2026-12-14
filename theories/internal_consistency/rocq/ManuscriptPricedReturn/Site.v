(** Pay the visible fields of the parent from its actual prior typing
    and physical pass, even when the principal cut used a larger donor. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Composition Double.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptReachSetup Require Models.
From ManuscriptCompactPassInput Require TypedWire.
From ManuscriptPositiveRouting Require HitTyping Settings RoundBudget.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedReturn Require Heights Shell Schedule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation paired := CertificateLabels.paired.
Local Ltac part h := first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in part r].

Section Hit.
Context G (e a:RoundLogic.env) oh ov F L U N x y cf cu count
 (models:derives G(HitTyping.models e)) (fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a oh ov F L U N x y cf cu count).
Let whole := and_left _ _ _ (HitTyping.whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit).
Lemma source_key : le G (HitTyping.app_cert a) (e 20).
Proof.
 exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 whole) ltac:(part fund)).
Qed.
Definition destination : Models.models G (e 2)(e 3)(e 6)(e 7)(e 8)(e 9) :=
 Models.Build_models _ _ _ _ _ _ _ (Settings.raw _ _ models)
   (Settings.dest_typing _ _ models) (Settings.dest_labels _ _ models).
Lemma rooms : Schedule.rooms G (e 20)(e 2)(e 6)(e 8).
Proof. constructor; eapply left_equality; [|apply reflexive| |apply reflexive| |apply reflexive]; part fund. Qed.

Context W R V H Z K c T (src : Models.models G W R V H Z K)
 (child : derives G (paired Z K V H (a 0)(a 1)(a 2)c x y T (a 12))).
Lemma output_wire : le G x (Double.ceiling (e 12)).
Proof.
 pose (p := fun j=>nth j[e 12;e 13;e 10;e 11;V;H;W;R;e 16;e 17;e 18;e 19;Succ(e 4);
  TypingProgram.ap (a 7)(a 8);TypingProgram.ap oh ov;Zero;x;y;count;a 0;
  a 1;a 2;HitTyping.app_cert a;a 14;a 12;a 1;a 2;c;T;a 12] Zero).
 apply (TypedWire.priced G p).
 apply and_intro; [apply and_intro; [exact (Settings.old_raw _ _ models)|exact (Settings.old_typing _ _ models)]|].
 apply and_intro; [apply and_intro; [exact(Models.raw src)|exact(Models.six src)]|].
 apply and_intro; [exact (Settings.phy_raw _ _ models)|].
 apply and_intro; [exact (Settings.phy_pass _ _ models)|].
 apply and_intro; [exact (HitTyping.entire_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit)|].
 exact (and_intro _ _ _ whole (and_left _ _ _ child)).
Qed.
Lemma visible : Install.fit G (it 768 (e 20)) [a 0;a 1;a 2;x;a 14;a 12].
Proof.
 assert (v0 : le G (e 12)(e 20)) by (part fund).
 pose (old := fun i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i whole)
   (transitive _ _ _ _ v0 (ArithmeticTermTowerBounds.increasing 768 G (e 20)))).
 assert (wire:le G x (it 768 (e 20))).
 { eapply transitive; [exact output_wire|]. eapply transitive;
   [apply (ArithmeticTermTowerBounds.monotone 2);part fund|apply ArithmeticTermTowerBounds.height_monotone;lia]. }
 repeat apply Conversion.cons_fit;first [exact (old 0)|exact (old 1)|exact (old 2)|exact wire|
   exact (old 5)|exact (old 6)|apply Conversion.nil_fit].
Qed.
End Hit.
Print Assumptions output_wire.
Print Assumptions visible.
