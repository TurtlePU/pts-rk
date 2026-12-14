(** Include both input banks and pay for a real oriented family comparison. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver.
From ManuscriptHitGeneration Require Tables Report.
From ManuscriptHitReturn Require Return.
From ManuscriptHitCaller Require FamilyPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition stage e:=FamilyPath.width(Tables.width e).
Definition width e:=Return.width(stage e)(stage e)(stage e).
Definition fields e a (p:env):=Report.fields(Tables.raw_width e)(p 0)(Tables.width e)(p 2)(p 3)
 (e 6)(e 7)(e 8)(a 5)(a 6)(a 7)(a 8)(a 12)(a 13)(a 14)(a 3).
Definition layout (e a r:env) i:=nth i [e 6;e 7;e 8;r 0;r 4;r 6;r 1;r 2;r 3;a 14;r 7;a 5;a 6] Zero.
Lemma stage_ren e f:rn f(stage e)=stage(act f e).
Proof. unfold stage,FamilyPath.width;rewrite ArithmeticTermTowerBounds.iterate_rename,Tables.width_ren;reflexivity. Qed.
Lemma width_ren e f:rn f(width e)=width(act f e).
Proof. unfold width;rewrite Return.width_ren,stage_ren;reflexivity. Qed.
Definition models G e p (b:Tables.bank G e p):Models.models G(Tables.raw_width e)(p 0)(Tables.width e)(p 2)(Tables.width e)(p 3):=
 Models.Build_models _ _ _ _ _ _ _ (Tables.raw b)(Tables.six b)(Tables.labels b).
Lemma including G e:le G(Tables.width e)(stage e).
Proof. apply ArithmeticTermTowerBounds.increasing. Qed.
Lemma before G e:Receiver.covers G(e 2)(e 0)(e 4)(Tables.width e).
Proof. eapply Receiver.larger;[apply Receiver.source|].
 exact(transitive _ _ _ _ (Tables.to_stage G e)(Tables.to_width G e)).
Qed.
Lemma generation G e:Receiver.covers G(Tables.raw_width e)(Tables.width e)(Tables.width e)(stage e).
Proof. eapply Receiver.larger;[|apply including];constructor;try apply reflexive.
 exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 36 G(Tables.raw_width e))(Tables.to_width G e)).
Qed.
Lemma reverse_fee G e:le G(Workspace.price(Tables.width e))(stage e).
Proof. apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
