(** Widths depend only on the three input checkers. Table codes stay local. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptHitCommon Require Receiver.
From ManuscriptHitDeletion Require Principal.
From ManuscriptHitFamilies Require Bank.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition donor W V L:=Add(Receiver.seed W V L)(Room.marks(Principal.mid W V L)).
Definition stage z:=Bank.width z.
Definition finish z:=Workspace.price(stage z).
Definition width W V L:=finish(donor W V L).
Lemma donor_ren W V L f:rn f(donor W V L)=donor(rn f W)(rn f V)(rn f L).
Proof.
 unfold donor,Receiver.seed,Room.marks;cbn [rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename,Principal.mid_ren;reflexivity.
Qed.
Lemma stage_ren z f:rn f(stage z)=stage(rn f z).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma finish_ren z f:rn f(finish z)=finish(rn f z).
Proof. unfold finish,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename,stage_ren;reflexivity. Qed.
Lemma width_ren W V L f:rn f(width W V L)=width(rn f W)(rn f V)(rn f L).
Proof. unfold width;rewrite finish_ren,donor_ren;reflexivity. Qed.
Lemma old G W V L:Receiver.covers G W V L(donor W V L).
Proof. eapply Receiver.larger;[apply Receiver.source|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma principal G W V L:let m:=Principal.mid W V L in
 Receiver.covers G(Room.raw m)(Room.six m)(Room.marks m)(donor W V L).
Proof.
 intro m;apply(Receiver.larger _ _ _ _ (Room.marks m));[constructor|
 apply ArithmeticDigitBounds.extend_left];try apply ArithmeticTermTowerBounds.height_monotone;try lia;apply reflexive.
Qed.
Lemma raw_fee G z:le G(Bank.raw_width z)(stage z).
Proof. apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma six_fee G z:le G z(stage z).
Proof. apply ArithmeticTermTowerBounds.increasing. Qed.
